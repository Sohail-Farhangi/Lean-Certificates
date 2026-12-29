/-
The primitive list and the order of checks follow Lake/CLI/Check.lean
in Lean 4.36.0-rc1 (Apache-2.0, Lean FRO, LLC, Henrik Böving).
This file reads already exported data. It does not build a project or
run an external kernel. Use the exported proof with a kernel as well.
-/
module

public import Lake.Check.Compare
public import Lake.Check.Axioms

/-!
# Local comparison of exported statements

The only imports come from the Lean toolchain. The declarations reach
this process as data. The additional equivalence is checked for axiom
dependencies alongside the advertised theorem.
-/

@[expose] public section

open Lake.Check

def primitives : Array Lean.Name := #[
  ``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.pow, ``Nat.gcd, ``Nat.div, ``Nat.mod,
  ``Nat.beq, ``Nat.ble, ``Nat.land, ``Nat.lor, ``Nat.xor, ``Nat.shiftLeft, ``Nat.shiftRight,
  ``String.ofList, ``Char.ofNat, ``List, ``eagerReduce, ``Nat, ``String, ``String.mk,
  ``Char, ``optParam, ``autoParam, ``semiOutParam, ``outParam
]

def allowed : Array Lean.Name := #[``propext, ``Quot.sound, ``Classical.choice]
def advertised : Array Lean.Name := #[`RankOne.Submission.theorem_1_1]
def auxiliary : Lean.Name := `RankOne.model_iff_orbit

def readExport (path : System.FilePath) : IO LeanExport.ExportedEnv := do
  LeanExport.parseStream <| .ofHandle (← IO.FS.Handle.mk path .read)

def main (args : List String) : IO Unit := do
  if args == ["targets"] then
    let roots := #[``Quot, ``Quot.mk, ``Quot.lift, ``Quot.ind] ++ advertised ++ allowed ++ primitives
    IO.println (String.intercalate " " (roots.toList.map Lean.Name.toString))
    return
  let [ch, sol] := args
    | throw (IO.userError "Expected targets, or paths to the challenge and solution exports.")
  let a ← readExport ch
  let b ← readExport sol
  IO.ofExcept (compareAt a b (advertised ++ allowed) #[] primitives)
  IO.ofExcept (checkAxioms b (advertised.push auxiliary) #[] allowed)
  IO.println "Lake.Check.compareAt accepted the exported challenge and solution."
  IO.println "Lake.Check.checkAxioms accepted Theorem 1.1 and the orbit equivalence."
