import RM
import Lean
open Lean
#eval show CoreM Unit from do
  let env ← getEnv
  for (n, ci) in env.constants do
    if (`RM).isPrefixOf n && !n.isInternal && ci.isTheorem then
      IO.println s!"THM {n}"
