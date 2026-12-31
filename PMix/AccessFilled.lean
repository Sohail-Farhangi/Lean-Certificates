module

public import PMix.AccessMisfit
public import PMix.AccessPull

/-! # Passing whole-space displacement to a later window -/
@[expose] public section
noncomputable section
namespace PMix.Zip
open PMix.Rauzy PMix.Sectors PMix.Reversal Set
open scoped Matrix

variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n] {B : Board e n}


variable {J : Subfield ℝ} {f : J} {T : Board f n} {c : ℝ}

open MeasureTheory
namespace Return
variable (C : B.Rows) (D : T.Rows)



variable (F : Return B T c)
include F

theorem filled [Countable K] [IsProbabilityMeasure C.area]
    {δ ε N L a k b : ℝ} (he : 0 < ε) (hr : ∀ i, δ ≤ B.r i) (hb : ∀ i, B.r i ≤ 1)
    (hv : C.Visits N) (hs : 0 ≤ b)
    (hL : c*(N+1) ≤ L) (ha : 4*a ≤ c*(ε*δ)) (hk : 2*k ≤ c*(ε*δ))
    {E : Set C.Points} (hm : MeasurableSet E) (hl : C.Layer E)
    (hd : ∀ t : ℝ, b < t → t < 4*a → 2*ε < C.area.real (C.fault E (c⁻¹*t))) :
    D.Displaced (unwrap C D c ⁻¹' E) L a k b := by
  apply D.displacement
  intro t ht ht' p
  have h₁ : 0 ≤ c⁻¹*t := mul_nonneg (inv_pos.mpr F.pos).le (hs.trans ht.le)
  have h₂ : c⁻¹*t ≤ ε * δ := (inv_mul_le_iff₀ F.pos).mpr (ht'.le.trans ha)
  obtain ⟨i,hi⟩ := C.core_band hm hl hr he h₁ h₂ (hd t ht ht')
  rw [F.hit_mass]
  refine hk.trans (mul_le_mul_of_nonneg_left (hi.le.trans ?_) F.pos.le)
  apply (C.hits_ge hv hb h₁ hl _ i).trans
  exact C.hits_mono _ _ ((le_inv_mul_iff₀ F.pos).mpr hL)

end Return
end PMix.Zip
