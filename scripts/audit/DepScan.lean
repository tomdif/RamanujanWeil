import RamanujanWeil.Arith.TFinal_Deligne
import RamanujanWeil.TauPort.RamanujanPetersson

open Lean Elab Command

/-! Dependency footprint: for every module, count the constants in the dependency closure of
`deligneBound` and `abs_tau_le_divisors_uncond`. Run with
`lake env lean scripts/audit/DepScan.lean` (about 9 minutes); output goes to
`.lake/depscan.txt`, one `Module count` line per module. -/

#eval show CommandElabM Unit from do
  let env ← getEnv
  let roots : List Name := [`RamanujanWeil.Arith.TFinal.deligneBound,
    `RamanujanWeil.TauPort.abs_tau_le_divisors_uncond]
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := roots.toArray
  while h : stack.size > 0 do
    let c := stack.back
    stack := stack.pop
    if seen.contains c then continue
    seen := seen.insert c
    match env.find? c with
    | none => pure ()
    | some ci =>
      for d in ci.getUsedConstantsAsSet.toList do
        if !seen.contains d then stack := stack.push d
  let mut counts : Std.HashMap Name Nat := {}
  for c in seen.toList do
    let m := match env.getModuleIdxFor? c with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `_current
    counts := counts.insert m (counts.getD m 0 + 1)
  let lines := counts.toList.map fun (m, n) => s!"{m} {n}"
  IO.FS.writeFile ".lake/depscan.txt"
    (String.intercalate "\n" lines)
  logInfo m!"constants in closure: {seen.size}, modules: {counts.size}"
