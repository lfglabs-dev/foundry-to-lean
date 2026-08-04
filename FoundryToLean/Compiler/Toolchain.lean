import FoundryToLean.Compiler.Types
import FoundryToLean.SecureIO

namespace Compiler.FoundrySpec

open Lean

/-- Tool versions are part of the importer trust boundary and report schema. -/
def pinnedSolcVersion : String := "0.8.33+commit.64118f21"
def pinnedForgeVersion : String := "1.5.0"

private def toolDiagnostic (code : String) (stage : Stage) (reason remedy : String) : Diagnostic := {
  code
  stage
  reason
  remedy
}

private def runProcess (cwd : System.FilePath) (cmd : String) (args : Array String)
    (input : Option String := none) : IO (Except Diagnostic String) := do
  try
    let output ← IO.Process.output { cmd, args, cwd := some cwd } input
    if output.exitCode == 0 then
      pure (.ok output.stdout)
    else
      pure (.error <| toolDiagnostic "FS_TOOL_PROCESS_FAILED" .toolchain
        s!"{cmd} exited with {output.exitCode}: {output.stderr.trimAscii.toString}"
        s!"Run `{cmd} --version` and fix the project/tool installation before importing.")
  catch error =>
    pure (.error <| toolDiagnostic "FS_TOOL_PROCESS_FAILED" .toolchain
      s!"Could not run {cmd}: {error}"
      s!"Install the pinned {cmd} version and ensure it is available on PATH.")

private def matchesPinnedVersion (cmd output expected : String) : Bool :=
  let lines := output.splitOn "\n" |>.map (·.trimAscii.toString)
  if cmd == "forge" then
    lines.contains s!"forge Version: {expected}-v{expected}"
  else
    let expectedPrefix := "Version: " ++ expected
    lines.any fun line => line == expectedPrefix || line.startsWith (expectedPrefix ++ ".")

private def verifyVersion (cwd : System.FilePath) (cmd expected : String) :
    IO (Except Diagnostic Unit) := do
  match ← runProcess cwd cmd #["--version"] with
  | .error error => pure (.error error)
  | .ok output =>
      if matchesPinnedVersion cmd output expected then
        pure (.ok ())
      else
        pure (.error <| toolDiagnostic "FS_TOOL_VERSION_MISMATCH" .toolchain
          s!"{cmd} version output does not match pinned version {expected}: {output.trimAscii.toString}"
          s!"Install exactly {cmd} {expected}; the importer does not accept unpinned compiler semantics.")

private def readSources (root : System.FilePath) (paths : List String) :
    IO (Except (List Diagnostic) (List SourceInput)) := do
  let realRoot ← try
      IO.FS.realPath root
    catch error =>
      return .error [toolDiagnostic "FS_SOURCE_PATH_INVALID" .toolchain
        s!"Could not resolve the Foundry root {root}: {error}"
        "Pass an existing readable Foundry project root."]
  let mut inputs := []
  let mut diagnostics := []
  for path in paths.mergeSort (· < ·) |>.eraseDups do
    let relative := System.FilePath.mk path
    if relative.isAbsolute || (path.splitOn "/").contains ".." then
      diagnostics := toolDiagnostic "FS_SOURCE_PATH_INVALID" .toolchain
        s!"Source path must stay beneath the Foundry root: {path}"
        "Pass a normalized project-relative Solidity source path." :: diagnostics
    else
      try
        let content ← FoundryToLean.SecureIO.readFileBeneath realRoot relative
        inputs := { path, content } :: inputs
      catch error =>
        let code := if error.toString.contains "FS_SECURE_PATH" then
            "FS_SOURCE_PATH_INVALID"
          else
            "FS_SOURCE_READ"
        diagnostics := toolDiagnostic code .toolchain
          s!"Could not read Solidity source {path}: {error}"
          "Use a readable regular file reached without symlinks beneath the Foundry project root." :: diagnostics
  if diagnostics.isEmpty then
    pure (.ok inputs.reverse)
  else
    pure (.error (sortDiagnostics diagnostics))

private def configValue? (config : Json) (name : String) : Option Json :=
  (config.getObjVal? name).toOption

/-- Deterministic source-only standard-json request using the compilation
settings that can change typed-AST/ABI interpretation.  Output remains limited
to source AST and ABI; bytecode is never requested. -/
def standardJsonInputWithConfig (sources : List SourceInput) (forgeConfig : Json) : Json :=
  let sourceObject := Json.mkObj <| sources.map fun source =>
    (source.path, Json.mkObj [("content", Json.str source.content)])
  let outputSelection := ("outputSelection", Json.mkObj [
    ("*", Json.mkObj [
      ("", Json.arr #[Json.str "ast"]),
      ("*", Json.arr #[Json.str "abi"])
    ])
  ])
  let forwarded := [
    configValue? forgeConfig "remappings" |>.map fun value => ("remappings", value),
    configValue? forgeConfig "evm_version" |>.map fun value => ("evmVersion", value),
    configValue? forgeConfig "via_ir" |>.map fun value => ("viaIR", value)
  ].filterMap id
  let optimizer := match configValue? forgeConfig "optimizer", configValue? forgeConfig "optimizer_runs" with
    | some enabled, some runs => [("optimizer", Json.mkObj [("enabled", enabled), ("runs", runs)])]
    | _, _ => []
  Json.mkObj [
    ("language", Json.str "Solidity"),
    ("sources", sourceObject),
    ("settings", Json.mkObj (outputSelection :: forwarded ++ optimizer))
  ]

/-- Source-only request with no project-specific settings, primarily useful for
callers that already canonicalized source-unit names and for focused tests. -/
def standardJsonInput (sources : List SourceInput) : Json :=
  standardJsonInputWithConfig sources (Json.mkObj [])

private def decodeForgeConfig (json : Json) : Except Diagnostic EffectiveForgeConfig := do
  let invariant ← json.getObjVal? "invariant" |>.mapError fun error =>
    toolDiagnostic "FS_CONFIG_INVALID" .config
      s!"Forge effective config has no invariant object: {error}"
      "Use Forge 1.5.0 and verify `forge config --json` in the project root."
  let failOnRevert ← invariant.getObjVal? "fail_on_revert" >>= Json.getBool? |>.mapError fun error =>
    toolDiagnostic "FS_CONFIG_INVALID" .config
      s!"Forge effective invariant.fail_on_revert is missing or not boolean: {error}"
      "Set `[invariant] fail_on_revert = true` in foundry.toml."
  pure { failOnRevert, invariant, raw := json }

private def solcErrors (json : Json) : List Diagnostic :=
  let entries := match json.getObjVal? "errors" >>= Json.getArr? with
    | .ok values => values.toList
    | .error _ => []
  entries.filterMap fun entry =>
    let severity := (entry.getObjVal? "severity" >>= Json.getStr?).toOption.getD ""
    if severity != "error" then none else
      let message := (entry.getObjVal? "formattedMessage" >>= Json.getStr?).toOption
        |>.getD ((entry.getObjVal? "message" >>= Json.getStr?).toOption.getD "solc error")
      some <| toolDiagnostic "FS_SOLC_COMPILE" .toolchain message.trimAscii.toString
        "Fix the Solidity compilation error under pinned solc before importing invariants."

/-- Invoke only pinned Forge/solc source interfaces.  The solc request asks for
source AST and ABI and deliberately contains no bytecode output selector. -/
def invokePinnedToolchain (request : ToolchainRequest) :
    IO (Except (List Diagnostic) ToolchainOutput) := do
  match ← verifyVersion request.root "forge" pinnedForgeVersion with
  | .error error => pure (.error [error])
  | .ok () =>
    match ← verifyVersion request.root "solc" pinnedSolcVersion with
    | .error error => pure (.error [error])
    | .ok () =>
      match ← readSources request.root request.sources with
      | .error errors => pure (.error errors)
      | .ok sources =>
        match ← runProcess request.root "forge" #["config", "--json"] with
        | .error error => pure (.error [error])
        | .ok configText =>
          match Json.parse configText with
          | .error error =>
              pure (.error [toolDiagnostic "FS_CONFIG_INVALID" .config
                s!"Could not parse Forge effective config JSON: {error}"
                "Verify `forge config --json` succeeds under Forge 1.5.0."])
          | .ok configJson =>
            match decodeForgeConfig configJson with
            | .error error => pure (.error [error])
            | .ok config =>
              let input := standardJsonInputWithConfig sources config.raw |>.compress
              match ← runProcess request.root "solc" #["--standard-json"] (some input) with
              | .error error => pure (.error [error])
              | .ok solcText =>
                match Json.parse solcText with
                | .error error =>
                    pure (.error [toolDiagnostic "FS_SOLC_OUTPUT_INVALID" .decode
                      s!"Could not parse solc standard-json output: {error}"
                      "Verify pinned solc succeeds and emits standard JSON."])
                | .ok solcJson =>
                    let errors := sortDiagnostics (solcErrors solcJson)
                    if errors.isEmpty then
                      pure (.ok {
                        solcVersion := pinnedSolcVersion
                        forgeVersion := pinnedForgeVersion
                        sources
                        config
                        solc := solcJson
                      })
                    else
                      pure (.error errors)

end Compiler.FoundrySpec
