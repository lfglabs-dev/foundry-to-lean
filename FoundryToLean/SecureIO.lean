import Std

namespace FoundryToLean.SecureIO

@[extern "f2l_secure_read_beneath"]
private opaque readFileBeneathImpl (root relative : @& String) : IO String

@[extern "f2l_secure_write_atomic_beneath"]
private opaque writeFileAtomicBeneathImpl
    (root relativeDir fileName content : @& String) : IO Unit

/-- Read a regular file using descriptor-relative, no-follow traversal beneath `root`. -/
def readFileBeneath (root relative : System.FilePath) : IO String :=
  readFileBeneathImpl root.toString relative.toString

/-- Create directories and atomically replace a regular artifact using descriptor-relative,
no-follow traversal beneath `root`. -/
def writeFileAtomicBeneath (root relativeDir : System.FilePath)
    (fileName content : String) : IO Unit :=
  writeFileAtomicBeneathImpl root.toString relativeDir.toString fileName content

end FoundryToLean.SecureIO
