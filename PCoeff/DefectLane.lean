module

public import PCoeff.DefectDistinct

/-! # Separation and target bounds for any pair of internal seams -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Defect
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
variable {X : Type*} [MeasurableSpace X] [MeasurableEq X] {μ : Measure X} [IsFiniteMeasure μ]
  {W : Axes μ} {k : ℕ} {p : Rows (Fin k)} {x z : Fin k → ℝ} {i j : Fin k}
  {d K M s t a b u v y : ℝ} {P : ℝ → ℝ → X}

open PMix.Fixed.Order
variable {m : Marks p} {g e : ℝ}


def spanGap (p : Rows (Fin k)) (i j : Fin k) (x : Fin k → ℝ) :=
  L p x j - L p x i

structure Lane (m : Marks p) (x z : Fin k → ℝ) (d g : ℝ) (i j : Fin k) : Prop where
  min : d ≤ spanGap p i j x
  last : spanGap p i j x + d ≤ x m.b
  unique : ∀ a c, |L p x a + spanGap p i j x - L p x c| < d → a = i ∧ c = j
  rise : spanGap p i j z ∈ Icc (-g) g

theorem Room.lane (h : Room m x z d g) (hh : Distinct p m.b x d)
    (hi : i ≠ m.a) (hj : j ≠ m.a) (hj' : j ≠ m.b) (ho : L p x i < L p x j) :
    Lane m x z d g i j := by
  have hn : j ≠ i := fun e ↦ (lt_irrefl _) (e ▸ ho)
  have h₁ : 0 < spanGap p i j x := sub_pos.mpr ho
  have H (a c) : |L p x a + spanGap p i j x - L p x c| < d → a = i ∧ c = j := by
    intro ht
    have he : diff p j i x - diff p c a x = L p x a + spanGap p i j x - L p x c := by
      change spanGap p i j x - (L p x c - L p x a) = _
      ring
    have he' := hh.2.2 j i c a hn (by rwa [he])
    exact ⟨he'.2.symm,he'.1.symm⟩
  refine ⟨?_,?_,H,?_⟩
  · by_contra! ht
    have he := H j j (by
      rw [add_comm,add_sub_cancel_right,abs_of_pos h₁]; exact ht)
    exact hn he.1
  · have ht := h.right_margin hj'
    have hu : L p x m.b + d ≤ x m.b := hh.2.1
    unfold spanGap
    linarith only [ht,hu,top_sum m x,h.left i hi,h.pos]
  unfold spanGap
  constructor <;> linarith only [(h.high i hi).1,(h.high i hi).2,(h.high j hj).1,(h.high j hj).2]

end Defect

end PMix.Fixed
