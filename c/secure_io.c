#define _POSIX_C_SOURCE 200809L

#include <lean/lean.h>

#include <errno.h>
#include <fcntl.h>
#include <stdarg.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/types.h>
#include <time.h>
#include <unistd.h>

#ifndef O_CLOEXEC
#define O_CLOEXEC 0
#endif
#ifndef O_DIRECTORY
#define O_DIRECTORY 0
#endif
#ifndef O_NOFOLLOW
#define O_NOFOLLOW 0
#endif

static lean_obj_res f2l_io_error(const char *operation, const char *path) {
    char message[1024];
    int saved_errno = errno;
    snprintf(message, sizeof(message), "%s %s: %s", operation, path, strerror(saved_errno));
    return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(message)));
}

static bool f2l_valid_component(const char *component) {
    return component[0] != '\0' && strcmp(component, ".") != 0 && strcmp(component, "..") != 0;
}

static bool f2l_valid_relative(const char *path, bool allow_dot) {
    if (path[0] == '\0' || path[0] == '/') {
        return false;
    }
    if (allow_dot && strcmp(path, ".") == 0) {
        return true;
    }
    const char *start = path;
    for (const char *cursor = path;; ++cursor) {
        if (*cursor == '/' || *cursor == '\0') {
            size_t length = (size_t)(cursor - start);
            if (length == 0 || (length == 1 && start[0] == '.') ||
                (length == 2 && start[0] == '.' && start[1] == '.')) {
                return false;
            }
            if (*cursor == '\0') {
                return true;
            }
            start = cursor + 1;
        }
    }
}

static int f2l_open_root(const char *root) {
    return open(root, O_RDONLY | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC);
}

/* Consumes root_fd and returns the final directory descriptor. */
static int f2l_open_dir_chain(int root_fd, const char *relative, bool create) {
    if (strcmp(relative, ".") == 0) {
        return root_fd;
    }
    char *copy = strdup(relative);
    if (copy == NULL) {
        close(root_fd);
        errno = ENOMEM;
        return -1;
    }
    int current = root_fd;
    char *save = NULL;
    for (char *component = strtok_r(copy, "/", &save);
         component != NULL;
         component = strtok_r(NULL, "/", &save)) {
        if (!f2l_valid_component(component)) {
            close(current);
            free(copy);
            errno = EINVAL;
            return -1;
        }
        if (create && mkdirat(current, component, 0755) != 0 && errno != EEXIST) {
            int saved_errno = errno;
            close(current);
            free(copy);
            errno = saved_errno;
            return -1;
        }
        int next = openat(current, component,
            O_RDONLY | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC);
        if (next < 0) {
            int saved_errno = errno;
            close(current);
            free(copy);
            errno = saved_errno;
            return -1;
        }
        close(current);
        current = next;
    }
    free(copy);
    return current;
}

static int f2l_write_all(int fd, const char *data, size_t size) {
    size_t offset = 0;
    while (offset < size) {
        ssize_t written = write(fd, data + offset, size - offset);
        if (written < 0) {
            if (errno == EINTR) {
                continue;
            }
            return -1;
        }
        offset += (size_t)written;
    }
    return 0;
}

LEAN_EXPORT lean_obj_res f2l_secure_read_beneath(
    b_lean_obj_arg root_obj,
    b_lean_obj_arg relative_obj,
    lean_obj_arg world) {
    (void)world;
    const char *root = lean_string_cstr(root_obj);
    const char *relative = lean_string_cstr(relative_obj);
    if (!f2l_valid_relative(relative, false)) {
        errno = EINVAL;
        return f2l_io_error("FS_SECURE_PATH: invalid relative read path", relative);
    }

    int root_fd = f2l_open_root(root);
    if (root_fd < 0) {
        return f2l_io_error("FS_SECURE_PATH: cannot open trusted root", root);
    }

    char *copy = strdup(relative);
    if (copy == NULL) {
        close(root_fd);
        errno = ENOMEM;
        return f2l_io_error("cannot allocate read path", relative);
    }
    char *slash = strrchr(copy, '/');
    const char *file_name = copy;
    int directory_fd = root_fd;
    if (slash != NULL) {
        *slash = '\0';
        file_name = slash + 1;
        directory_fd = f2l_open_dir_chain(root_fd, copy, false);
        if (directory_fd < 0) {
            free(copy);
            return f2l_io_error("FS_SECURE_PATH: cannot traverse read path", relative);
        }
    }

    int fd = openat(directory_fd, file_name, O_RDONLY | O_NOFOLLOW | O_CLOEXEC);
    if (fd < 0) {
        int saved_errno = errno;
        close(directory_fd);
        free(copy);
        errno = saved_errno;
        const char *operation =
            (saved_errno == EACCES || saved_errno == EPERM)
                ? "FS_SECURE_READ: cannot open regular file beneath root"
                : "FS_SECURE_PATH: cannot open regular file beneath root";
        return f2l_io_error(operation, relative);
    }
    close(directory_fd);

    struct stat metadata;
    if (fstat(fd, &metadata) != 0) {
        int saved_errno = errno;
        close(fd);
        free(copy);
        errno = saved_errno;
        return f2l_io_error("cannot inspect regular file beneath root", relative);
    }
    if (!S_ISREG(metadata.st_mode)) {
        close(fd);
        free(copy);
        errno = EINVAL;
        return f2l_io_error("FS_SECURE_PATH: path is not a regular file", relative);
    }

    size_t capacity = metadata.st_size > 0 ? (size_t)metadata.st_size : 4096;
    if (capacity > 268435456U) {
        close(fd);
        free(copy);
        errno = EFBIG;
        return f2l_io_error("file exceeds secure read limit", relative);
    }
    char *buffer = malloc(capacity + 1);
    if (buffer == NULL) {
        close(fd);
        free(copy);
        errno = ENOMEM;
        return f2l_io_error("cannot allocate read buffer", relative);
    }

    size_t length = 0;
    while (true) {
        if (length == capacity) {
            if (capacity >= 268435456U) {
                free(buffer);
                close(fd);
                free(copy);
                errno = EFBIG;
                return f2l_io_error("file exceeds secure read limit", relative);
            }
            size_t next_capacity = capacity * 2;
            if (next_capacity > 268435456U) {
                next_capacity = 268435456U;
            }
            char *next = realloc(buffer, next_capacity + 1);
            if (next == NULL) {
                free(buffer);
                close(fd);
                free(copy);
                errno = ENOMEM;
                return f2l_io_error("cannot grow read buffer", relative);
            }
            buffer = next;
            capacity = next_capacity;
        }
        ssize_t count = read(fd, buffer + length, capacity - length);
        if (count < 0) {
            if (errno == EINTR) {
                continue;
            }
            free(buffer);
            close(fd);
            free(copy);
            return f2l_io_error("cannot read regular file beneath root", relative);
        }
        if (count == 0) {
            break;
        }
        length += (size_t)count;
    }
    close(fd);
    free(copy);
    buffer[length] = '\0';
    lean_obj_res value = lean_mk_string_from_bytes(buffer, length);
    free(buffer);
    return lean_io_result_mk_ok(value);
}

LEAN_EXPORT lean_obj_res f2l_secure_write_atomic_beneath(
    b_lean_obj_arg root_obj,
    b_lean_obj_arg relative_dir_obj,
    b_lean_obj_arg file_name_obj,
    b_lean_obj_arg content_obj,
    lean_obj_arg world) {
    (void)world;
    const char *root = lean_string_cstr(root_obj);
    const char *relative_dir = lean_string_cstr(relative_dir_obj);
    const char *file_name = lean_string_cstr(file_name_obj);
    const char *content = lean_string_cstr(content_obj);
    size_t content_size = lean_string_size(content_obj) - 1;

    if (!f2l_valid_relative(relative_dir, true) || !f2l_valid_component(file_name) ||
        strchr(file_name, '/') != NULL) {
        errno = EINVAL;
        return f2l_io_error("FS_SECURE_PATH: invalid relative write path", relative_dir);
    }

    int root_fd = f2l_open_root(root);
    if (root_fd < 0) {
        return f2l_io_error("FS_SECURE_PATH: cannot open trusted root", root);
    }
    int directory_fd = f2l_open_dir_chain(root_fd, relative_dir, true);
    if (directory_fd < 0) {
        return f2l_io_error("FS_SECURE_PATH: cannot traverse output directory", relative_dir);
    }

    int temporary_fd = -1;
    char temporary_name[160];
    for (unsigned attempt = 0; attempt < 128; ++attempt) {
        struct timespec now;
        clock_gettime(CLOCK_MONOTONIC, &now);
        snprintf(temporary_name, sizeof(temporary_name),
            ".foundry-generated.tmp.%ld.%ld.%u",
            (long)getpid(), (long)now.tv_nsec, attempt);
        temporary_fd = openat(directory_fd, temporary_name,
            O_WRONLY | O_CREAT | O_EXCL | O_NOFOLLOW | O_CLOEXEC, 0644);
        if (temporary_fd >= 0 || errno != EEXIST) {
            break;
        }
    }
    if (temporary_fd < 0) {
        int saved_errno = errno;
        close(directory_fd);
        errno = saved_errno;
        return f2l_io_error("cannot create exclusive temporary artifact", relative_dir);
    }

    int write_error = 0;
    if (f2l_write_all(temporary_fd, content, content_size) != 0) {
        write_error = errno;
    } else if (fsync(temporary_fd) != 0) {
        write_error = errno;
    }
    if (close(temporary_fd) != 0 && write_error == 0) {
        write_error = errno;
    }
    if (write_error != 0) {
        unlinkat(directory_fd, temporary_name, 0);
        close(directory_fd);
        errno = write_error;
        return f2l_io_error("cannot write temporary artifact", relative_dir);
    }
    if (renameat(directory_fd, temporary_name, directory_fd, file_name) != 0) {
        int saved_errno = errno;
        unlinkat(directory_fd, temporary_name, 0);
        close(directory_fd);
        errno = saved_errno;
        return f2l_io_error("cannot atomically install artifact", relative_dir);
    }
    if (fsync(directory_fd) != 0) {
        int saved_errno = errno;
        close(directory_fd);
        errno = saved_errno;
        return f2l_io_error("cannot synchronize output directory", relative_dir);
    }
    close(directory_fd);
    return lean_io_result_mk_ok(lean_box(0));
}
