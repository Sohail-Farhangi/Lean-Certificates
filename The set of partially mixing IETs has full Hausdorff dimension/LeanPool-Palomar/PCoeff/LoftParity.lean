module

public import PCoeff.LoftQuadratic

/-! # Parity of the integer statistic through the triangular pairing -/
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


namespace Relay
variable {j o h : ℕ} {g v : Fin k → ℝ} {e : ℝ}


namespace Loft
variable {α β : ℝ} {M N : ℕ}

open PMix.Window PMix.Fixed.Absolute.Frame Matrix
variable {w : Fin k} {A : Matrix (Fin k) (Fin k) ℝ}


theorem Split.letter (h : Split p A) (x : Fin k → ℝ) (i : Fin k) :
    p.jump x i = B A (vector [i]) x - B A x (vector [i]) := by
  have he := h.basic x (vector [i])
  rw [Traverse.Region.vector_one,dotProduct_single,mul_one,height_jump,Pi.neg_apply] at he
  rw [Traverse.Region.vector_one]
  linarith only [he]

theorem Split.axis (h : Split p A) (i : Fin k) : B A (vector [i]) (vector [i]) = 0 := by
  rw [Traverse.Region.vector_one,B,single_vecMul,one_smul,dotProduct_single,mul_one]
  exact h.diag i

theorem Split.expansion (h : Split p A) (U : List (Fin k)) :
    ∃ t, Whole t ∧ B A (vector U) (vector U) = skewSum p U + 2*t := by
  induction U with
  | nil =>
    have he : vector ([] : List (Fin k)) = 0 := by ext; simp [vector,Rauzy.visits]
    exact ⟨0,⟨0,by simp⟩,by simp [B,skewSum,he]⟩
  | cons i U ih =>
    obtain ⟨t,ht,hh⟩ := ih
    refine ⟨t + B A (vector U) (vector [i]),ht.add
      (h.whole_B (vector_grid U) (vector_grid [i])),?_⟩
    rw [cons_vector,B_add,h.axis,hh,skewSum,h.letter]
    ring

theorem Split.parity (h : Split p A) (hp : p.Valid) (hx : ∀ i, 0 < x i) (hd : 0 < d)
    (hi : Function.Injective (fun l : ℕ ↦ (p.iet x)^[l] a))
    (ha : Run p x f n d a) :
    ∃ t, Whole t ∧ Q A f = 1 + pay (p.iet x) a d a n + 2*t := by
  obtain ⟨U,hU,rfl,rfl⟩ := ha
  obtain ⟨t,ht,he⟩ := h.expansion U
  refine ⟨_,(whole_rank (p.iet x) U.length a (a-d)).sub ht,?_⟩
  rw [Q,Prism.Hinge.Ink.total,he]
  linarith only [identity hp hx hd hi hU]

end Loft
end Relay
end RankBand
end PMix.Fixed
