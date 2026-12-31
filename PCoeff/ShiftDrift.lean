module

public import PCoeff.TraverseReturn
public import PCoeff.TraverseShift

/-! # Horizontal drift fits inside the unweighted loss of starts -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Traverse
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock Matrix
open scoped Matrix Classical
variable {k n m : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {i j o w : Fin k}
  {x y z f τ : Fin k → ℝ} {A B U : List (Fin k)}
  {a b c d s t u : ℝ} {G F : Set ℝ}


theorem drift_le (hp : p.Valid) (hx : ∀ i, 0 < x i) (ha : (works p x f).Nonempty) :
    |p.jump x ⬝ᵥ f| ≤ missed p x f := by
  obtain ⟨a,b,hb⟩ := ha
  obtain ⟨ha,hb,he⟩ := start_end hp hx hb
  by_contra! ht
  obtain ⟨d,hd,hd'⟩ := exists_between ht
  have h₀ : 0 ≤ d := measureReal_nonneg.trans hd.le
  have hm : |p.jump x ⬝ᵥ f| ≤ ∑ i, x i := abs_le.mpr
    ⟨by linarith only [ha.2,hb.1,he],by linarith only [ha.1,hb.2,he]⟩
  exact hd'.not_ge (displacement_bound hp hx rfl h₀ (hd'.le.trans hm) hd)

theorem Wide.scale (H : Wide p w x d) (ha : 0 < a) :
    Wide p w (a • x) (a*d) := by
  refine ⟨H.rail,fun i ↦ mul_pos ha (H.pos i),
    fun i ↦ mul_le_mul_of_nonneg_left (H.lower i) ha.le,?_,mul_pos ha H.fee⟩
  rw [position_smul,Pi.smul_apply,smul_eq_mul,← mul_add]
  exact mul_le_mul_of_nonneg_left H.room ha.le

end Traverse
end PMix.Fixed
