import LeanChecker

-- Use the same replay function as leanchecker, with an exact module name.
#eval show IO Unit from do
  let some name ← IO.getEnv "CHECK_MODULE" | throw <| IO.userError "missing module"
  replayFromImports name.toName
  IO.println s!"Replayed {name}"
