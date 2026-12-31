module

public import PMix.ZipScale

/-! # Reversal chart after a change of scales -/
@[expose] public section
noncomputable section
namespace PMix.Zip
open PMix.Rauzy PMix.Sectors PMix.Reversal Set
open scoped Matrix

variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n] {B : Board e n}
    {X : Type*} {P : ℝ → ℝ → X} {H : Motion X} {d : ℝ}

variable {α : Type*} [DecidableEq α] {p : Rows α} {x a : α → ℝ} {c : ℝ}

theorem Chart.rescale (hc : 0 < c) (F : Chart H P (c*d) p (c • x) (c⁻¹ • a)) :
    Chart (scaled H c) (represent P c) d p x a := by
  have hi := inv_pos.mpr hc
  obtain ⟨h₁,h₂,h₃,ho,ha,ht,hb⟩ := F
  simp only [roof_smul,Pi.smul_apply,smul_eq_mul,L,R,position_smul] at h₁ h₂ h₃ ho ha ht hb
  constructor
  · exact fun i ↦ pos_of_mul_pos_right (h₁ i) hi.le
  · exact fun i ↦ nonneg_of_mul_nonneg_right (h₂ i) hi
  · intro i
    exact nonpos_of_mul_nonpos_right (h₃ i) hi
  · intro i u hu t
    simpa only [represent,L,R,mul_add] using ho i _ (stretch hc hu) (c⁻¹*t)
  · intro i u s t hu hs ht
    have hw := ha i _ (c*s) _ (stretch hc hu)
      (by rw [← mul_add]; exact stretch hc hs) (stretch hi ht)
    simpa only [represent,L,mul_add,scaled] using hw
  · intro i t hh
    exact West.rescale hc (ht i _ (stretch hi hh))
  intro i t hh
  exact West.rescale hc (hb i _ ⟨mul_le_mul_of_nonneg_left hh.1 hi.le,
    mul_neg_of_pos_of_neg hi hh.2⟩)

end PMix.Zip
