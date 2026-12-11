import Lean
/-!
Keeps `import FEL` (and so Mathlib) loaded, and checks one world per request (written by Claude).

Loading Mathlib's 4,000 .olean files takes minutes from a slow disk, while checking a world takes
milliseconds, so `fel_lean.py` starts this once and reuses it. Run with `lean --run FELServer.lean`
and LEAN_PATH set to the FEL and Mathlib build folders.

Protocol, one JSON object per line: the request is `{"source": "<a World.lean>"}`. The source's
`import FEL` line is dropped (the imports are already loaded) and its line numbers are kept. The reply
is each message as `lean --json` prints it, then `{"done": true}`.
-/
open Lean Elab

def withoutImports (source : String) : String :=
  "\n".intercalate (source.splitOn "\n" |>.map fun line => if line.startsWith "import " then "" else line)

def check (env : Environment) (source : String) : IO Unit := do
  let inputCtx := Parser.mkInputContext (withoutImports source) "World.lean"
  let opts := Elab.async.set {} false
  let state ← IO.processCommands inputCtx {} (Command.mkState env {} opts)
  for message in state.commandState.messages.toList do
    IO.println (← message.toJson).compress

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `FEL }] {} (loadExts := true) (leakEnv := true)
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  IO.println (Json.mkObj [("ready", true)]).compress
  stdout.flush
  repeat
    let line ← stdin.getLine
    if line.isEmpty then return
    match Json.parse line >>= (·.getObjValAs? String "source") with
    | .ok source =>
      try check env source
      catch error => IO.println (Json.mkObj [("severity", "error"), ("data", toString error)]).compress
    | .error problem => IO.println (Json.mkObj [("severity", "error"), ("data", problem)]).compress
    IO.println (Json.mkObj [("done", true)]).compress
    stdout.flush
