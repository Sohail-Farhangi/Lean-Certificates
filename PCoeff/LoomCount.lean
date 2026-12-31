module

public import PCoeff.LoomTrace

/-! # Reading the visit vector from one color class -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

variable {v : Fin k → ℝ}

namespace Thread
variable {e : Arrow (Fin k)} {C D : Fin k → List Bool} {y : Fin k → ℝ} {σ : Side}

open Rank
variable {α : Type} [Fintype α] {Y Z : α → ℝ} {F' : α → Fin k} {K : Fin k → List α} {m n : ℕ}


omit [Fintype α] in
theorem list_cost (c : α → Bool) (b : Bool) (L : List α) :
    ((L.map c).count b : ℝ) = (L.map (fun i ↦ if c i = b then (1:ℝ) else 0)).sum := by
  induction L with
  | nil => simp
  | cons i L ih =>
    by_cases hi : c i = b
    · simp [hi,ih,add_comm]
    simp [hi,ih]

theorem tint_count (c : α → Bool) (b : Bool) (i : Fin k) :
    count b (tint (samples F' Y) c) i =
      ∑ j, if F' j = i then if c j = b then (1:ℝ) else 0 else 0 := by
  rw [count,tint,list_cost,← List.sum_toFinset _ (samples_once ..)]
  rw [show (samples F' Y i).toFinset = Finset.univ.filter (fun j ↦ F' j = i)
    by ext; simp [samples_mem],Finset.sum_filter]

theorem vector_eq (D : Fin n → Fin k) (i : Fin k) :
    vector (List.ofFn D) i = ∑ j, if D j = i then (1:ℝ) else 0 := by
  have h := tally_eq (List.ofFn D) (Pi.single i 1)
  rw [single_dotProduct,one_mul,List.map_ofFn,List.sum_ofFn] at h
  simpa only [Function.comp_apply,Pi.single_apply] using h

end Thread

end Hinge

end Prism
end PMix.Fixed
