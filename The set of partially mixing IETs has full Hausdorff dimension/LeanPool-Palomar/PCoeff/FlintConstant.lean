module

public import PCoeff.FlintOrder

/-! # A directed word starting and ending in the same label is constant -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed



namespace RankBand
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
open scoped Matrix
variable {k n m l : ℕ} {p : Rows (Fin k)} {x z f : Fin k → ℝ} {i j : Fin k}
  {a b c d r s t u v y : ℝ} {T : ℝ → ℝ} {U V : List (Fin k)}


namespace Harbor
open Traverse Traverse.Region
variable {q r : Rows (Fin k)} {e : Arrow (Fin k)} {M : List (Arrow (Fin k))}
  {y v : Fin k → ℝ} {N : ℕ}

namespace Flint
open Prism.Hinge.Strand Matrix
variable {w : Fin k} {A B : List (Fin k)} {g : Fin k → ℝ}


theorem constant (hp : p.Valid) (hx : ∀ j, 0 < x j)
    (hf : follows p x U a b) (h : Directed p x U)
    (ha : a ∈ piece p.top x i) (hb : b ∈ piece p.top x i) :
    vector U = (U.length:ℝ) • Pi.single i 1 := by
  induction U generalizing a with
  | nil => ext; simp [vector,visits]
  | cons j U ih =>
    rw [follows] at hf
    obtain rfl := piece_unique hx ha hf.1 (hp.2.2 i).1 (hp.2.2 j).1
    have h₁ : Directed p x U ∧ p.iet x a ∈ piece p.top x i := by
      rcases h with h|h
      · have ht : ∀ j ∈ U, 0 ≤ p.jump x j := fun j hj ↦ h j (List.mem_cons_of_mem _ hj)
        refine ⟨.inl ht,ha.1.trans ?_,(ascend hp hx hf.2 ht).trans_lt hb.2⟩
        rw [hp.iet_apply hx ha]
        exact le_add_of_nonneg_right (h _ List.mem_cons_self)
      have ht : ∀ j ∈ U, p.jump x j ≤ 0 := fun j hj ↦ h j (List.mem_cons_of_mem _ hj)
      refine ⟨.inr ht,hb.1.trans (descend_word hp hx hf.2 ht),lt_of_le_of_lt ?_ ha.2⟩
      rw [hp.iet_apply hx ha]
      exact add_le_of_nonpos_right (h _ List.mem_cons_self)
    rw [cons_vector,vector_one,ih hf.2 h₁.1 h₁.2,List.length_cons,Nat.cast_add,Nat.cast_one,
      add_smul,one_smul,add_comm]

end Flint
end Harbor
end RankBand
end PMix.Fixed
