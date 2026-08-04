import Lake
open System Lake DSL

package «foundry-to-lean» where
  version := v!"0.1.0"

require verity from git
  "https://github.com/lfglabs-dev/verity.git"@"4895d4fc0d5d1a3bb4583e30c7d9170c3da3d736"

target secure_io.o pkg : FilePath := do
  let objectFile := pkg.buildDir / "c" / "secure_io.o"
  let source ← inputTextFile <| pkg.dir / "c" / "secure_io.c"
  let weakArgs := #["-I", (← getLeanIncludeDir).toString]
  buildO objectFile source weakArgs #["-fPIC", "-Wall", "-Wextra", "-Werror"] "cc" getLeanTrace

extern_lib libfoundry_secure_io pkg := do
  let objectFile ← secure_io.o.fetch
  let name := nameToStaticLib "foundry_secure_io"
  buildStaticLib (pkg.staticLibDir / name) #[objectFile]

@[default_target]
lean_lib FoundryToLean where
  globs := #[
    .one `FoundryToLean.Semantics,
    .one `FoundryToLean.SecureIO,
    .one `FoundryToLean.ModuleInput,
    .one `FoundryToLean.Compiler.Types,
    .one `FoundryToLean.Compiler.Toolchain,
    .one `FoundryToLean.Compiler.Decoder,
    .one `FoundryToLean.Compiler.Lowering,
    .one `FoundryToLean.Compiler.Linkage,
    .one `FoundryToLean.Compiler.Pipeline,
    .one `FoundryToLean.Compiler.Report,
    .one `FoundryToLean.Compiler.Emitter,
    .one `FoundryToLean.Compiler
  ]

@[default_target]
lean_lib FoundryToLeanTests where
  globs := #[
    .one `FoundryToLean.SemanticsTest,
    .one `FoundryToLean.ModuleInputTest,
    .one `FoundryToLean.Compiler.Test,
    .one `FoundryToLean.Compiler.EmitterTest,
    .one `FoundryToLean.UnsafeModuleFixture,
    .one `FoundryToLean.Fixture,
    .one `FoundryToLean.FixtureGenerated.FoundryGenerated,
    .one `FoundryToLean.FixtureGenerated.Proofs
  ]

@[default_target]
lean_lib BalancerReClammExample where
  srcDir := "examples/balancer-reclamm"
  globs := #[
    .one `BalancerReClamm.Model,
    .one `BalancerReClamm.Adapter,
    .one `BalancerReClamm.Generated.FoundryGenerated,
    .one `BalancerReClamm.Proofs
  ]

@[default_target]
lean_exe «verity-foundry» where
  root := `FoundryToLeanMain
  supportInterpreter := true

lean_exe «secure-io-test» where
  root := `FoundryToLean.SecureIOTest
