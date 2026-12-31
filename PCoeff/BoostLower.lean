module

public import PCoeff.BoostNear

/-! # A weighted lower bound on a disjoint alphabet -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
open Matrix PMix.Window PMix.Tree PMix.Wedge Finset
open scoped Matrix
namespace PMix.Fixed.Boost

variable {k : ℕ} {δ ρ : ℝ} {ι η : Type*} [Fintype ι] [Fintype η]
  {A : ι → Square k} {D : η → Square k} (P : Dictionary ι) (Q : Dictionary η)
  (hp : 0 < ρ) (hl : ρ < 1)

theorem lower (f : ι ⊕ η → ℝ) {a b : ℝ}
    (ha : ∀ i, a ≤ f (.inl i)) (hb : ∀ j, b ≤ f (.inr j)) :
    (1-ρ)*a + ρ*b ≤ ∑ i, (mix P Q hp hl).free i * f i := by
  rw [split]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hl.le))
    (mul_le_mul_of_nonneg_left ?_ hp.le)
  · calc
      a = ∑ i, P.free i * a := by rw [← sum_mul,P.total,one_mul]
      _ ≤ _ := sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (ha i) (P.pos i).le
  · calc
      b = ∑ i, Q.free i * b := by rw [← sum_mul,Q.total,one_mul]
      _ ≤ _ := sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hb j) (Q.pos j).le

end PMix.Fixed.Boost
