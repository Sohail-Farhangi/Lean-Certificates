module

public import PCoeff.GroupingDrift
public import PCoeff.NearbyLaw

/-! # A mixture of two arbitrary finite laws -/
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

def mix : Dictionary (ι ⊕ η) where
  free := Sum.elim (fun i ↦ (1-ρ)*P.free i) (fun i ↦ ρ*Q.free i)
  pos i := by
    cases i with
    | inl i => exact mul_pos (sub_pos.mpr hl) (P.pos i)
    | inr i => exact mul_pos hp (Q.pos i)
  total := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr,← mul_sum,P.total,Q.total]
    ring
  period := .inl P.period

theorem split (f : ι ⊕ η → ℝ) :
    ∑ i, (mix P Q hp hl).free i * f i =
      (1-ρ) * (∑ i, P.free i * f (.inl i)) + ρ * (∑ i, Q.free i * f (.inr i)) := by
  rw [Fintype.sum_sum_type,mul_sum,mul_sum]
  simp only [mix,Sum.elim_inl,Sum.elim_inr,mul_assoc]

end PMix.Fixed.Boost
