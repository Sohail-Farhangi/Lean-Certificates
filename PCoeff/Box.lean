module

public import PCoeff.Slice

/-! # Probability of boxes in a product sample -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {P : Law ι} {Q : Law κ} {y : ι → Space d} {t : κ → ℝ} {r s R A J τ : ℝ}


theorem Law.box {E : Set (ι × κ)} {U : Set ι} {W : Set κ} (h : E ⊆ U ×ˢ W) :
    (P.prod Q).prob E ≤ P.prob U * Q.prob W := by
  simp only [Law.prob,P.prod_avg]
  rw [← P.right]
  apply P.mono
  intro i
  rw [← Q.left]
  apply Q.mono
  intro j
  by_cases he : (i,j) ∈ E
  · have hu := h he
    rw [indicator_of_mem he,indicator_of_mem hu.1,indicator_of_mem hu.2,mul_one]
  rw [indicator_of_notMem he]
  exact mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)

def thicken (y : ι → Space d) (t : κ → ℝ) (a : ι × κ) := t a.2 • y a.1

variable {H U : ℝ}

theorem thicken_event (S : Slice y H U) (h : ∀ i, 1 ≤ t i) (x : Space d) {a : ι × κ}
    (ha : ‖thicken y t a - x‖ ≤ r) :
    (P.prod Q).prob {i | ‖thicken y t i - x‖ ≤ r} ≤
      P.prob {i | ‖y i - y a.1‖ ≤ widen H U * r} *
      Q.prob {j | |t j - t a.2| ≤ 2*H*r} := by
  apply Law.box
  intro i hi
  exact S.recover i.1 a.1 (h i.2) (a' := t a.2)
    (by rw [two_mul]; exact (norm_sub_le_norm_sub_add_norm_sub (thicken y t i)
      x (thicken y t a)).trans (add_le_add hi (by rwa [norm_sub_rev])))

def spreadCost (d : ℕ) (H U : ℝ) := (widen H U)^(d-1) * (3*(2*H))

omit [Fintype ι] in
theorem widen_one (S : Slice y H U) : 1 ≤ widen H U := by
  unfold widen
  have h₀ := zero_le_one.trans S.hn
  linarith only [mul_nonneg h₀ S.un]

end Radial

end PMix.Fixed
