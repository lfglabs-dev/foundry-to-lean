import FoundryToLean.SecureIO

namespace FoundryToLean.SecureIOTest

open FoundryToLean.SecureIO

private def expectTrue (label : String) (condition : Bool) : IO Unit := do
  if !condition then
    throw <| IO.userError s!"test failed: {label}"
  IO.println s!"✓ {label}"

private def expectFailure (label : String) (action : IO α) : IO Unit := do
  let failed ← try
      let _ ← action
      pure false
    catch _ =>
      pure true
  expectTrue label failed

private def ignoreFailure (action : IO Unit) : IO Unit :=
  try action catch _ => pure ()

private def createSymlink (target link : System.FilePath) : IO Unit := do
  let result ← IO.Process.output {
    cmd := "ln"
    args := #["-s", target.toString, link.toString]
  }
  if result.exitCode != 0 then
    throw <| IO.userError s!"could not create test symlink: {result.stderr}"

private def spawnRacer (script : String) : IO (IO.Process.Child { stdout := .null, stderr := .null }) :=
  IO.Process.spawn {
    cmd := "bash"
    args := #["-c", script]
    stdout := .null
    stderr := .null
  }

private def stopRacer (child : IO.Process.Child { stdout := .null, stderr := .null }) : IO Unit := do
  try child.kill catch _ => pure ()
  try let _ ← child.wait catch _ => pure ()

private def runTests : IO Unit := do
  let root ← IO.FS.createTempDir
  let outside ← IO.FS.createTempDir
  try
    IO.FS.writeFile (root / "source.sol") "contract Safe {}"
    let source ← readFileBeneath root "source.sol"
    expectTrue "descriptor-relative reads accept regular files beneath the root"
      (source == "contract Safe {}")

    IO.FS.writeFile (outside / "outside.sol") "contract Outside {}"
    createSymlink (outside / "outside.sol") (root / "source-link.sol")
    expectFailure "descriptor-relative reads reject final symlinks"
      (readFileBeneath root "source-link.sol")

    let sourceRace := root / "source-race.sol"
    let sourceRaceNext := root / ".source-race.next"
    IO.FS.writeFile sourceRace "contract SafeRace {}"
    let readScript := "while true; do ln -sfn " ++ (outside / "outside.sol").toString ++
      " " ++ sourceRaceNext.toString ++ "; mv -Tf " ++ sourceRaceNext.toString ++
      " " ++ sourceRace.toString ++ "; printf 'contract SafeRace {}' > " ++
      sourceRaceNext.toString ++ "; mv -Tf " ++ sourceRaceNext.toString ++ " " ++
      sourceRace.toString ++ "; done"
    let readRacer ← spawnRacer readScript
    try
      for _ in List.range 1000 do
        let raced? ← try some <$> readFileBeneath root "source-race.sol" catch _ => pure none
        match raced? with
        | some raced =>
            if raced != "contract SafeRace {}" then
              throw <| IO.userError "race escaped the trusted source root"
        | none => pure ()
    finally
      stopRacer readRacer
    expectTrue "a racing source swap never reads outside the trusted root" true

    createSymlink outside (root / "output-link")
    expectFailure "descriptor-relative writes reject escaping directory symlinks"
      (writeFileAtomicBeneath root "output-link" "FoundryGenerated.lean" "unsafe")
    expectTrue "rejected output symlinks never create an external artifact"
      (!(← (outside / "FoundryGenerated.lean").pathExists))

    let outputRace := root / "output-race"
    IO.FS.createDir outputRace
    let writeScript := "while true; do rm -rf " ++ outputRace.toString ++
      "; ln -s " ++ outside.toString ++ " " ++ outputRace.toString ++
      " 2>/dev/null || true; rm -f " ++ outputRace.toString ++
      "; mkdir " ++ outputRace.toString ++ " 2>/dev/null || true; done"
    let writeRacer ← spawnRacer writeScript
    try
      for index in List.range 500 do
        ignoreFailure <|
          writeFileAtomicBeneath root "output-race" "FoundryGenerated.lean" s!"safe-{index}"
    finally
      stopRacer writeRacer
    expectTrue "a racing output-directory swap never installs outside the trusted root"
      (!(← (outside / "FoundryGenerated.lean").pathExists))

    writeFileAtomicBeneath root "nested/output" "FoundryGenerated.lean" "safe"
    expectTrue "descriptor-relative writes atomically create nested output directories"
      ((← IO.FS.readFile (root / "nested" / "output" / "FoundryGenerated.lean")) == "safe")
  finally
    IO.FS.removeDirAll root
    IO.FS.removeDirAll outside

def main : IO UInt32 := do
  runTests
  pure 0

end FoundryToLean.SecureIOTest

def main : IO UInt32 := FoundryToLean.SecureIOTest.main
