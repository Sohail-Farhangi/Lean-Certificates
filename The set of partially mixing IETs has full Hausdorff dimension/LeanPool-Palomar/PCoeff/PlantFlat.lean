module

public import PCoeff.PlantFree

/-! # Free cylinders indexed by finite functions -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

open Real Pressure PMix.Tree
open scoped Classical
namespace Plant
variable {α ι : Type} [Fintype ι] {G : Gauge α} {p ε : ℝ} {n : ℕ}


variable (P : Dictionary ι)

def flat (ω : ℕ → ι) (n : ℕ) : Fin n → ι := fun i ↦ ω i

omit [Fintype ι] in
theorem flat_word (ω : ℕ → ι) (n : ℕ) : word ω n = List.ofFn (flat ω n) := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    rw [word,ih,List.ofFn_succ',List.concat_eq_append]
    rfl

theorem flat_mass (v : Fin n → ι) :
    P.mass (fun _ ↦ False) (List.ofFn v) = ∏ i, P.free (v i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ',List.concat_eq_append,Dictionary.append,ih,Fin.prod_univ_castSucc]
    simp [Dictionary.step]

end Plant


end Radial

end PMix.Fixed
