module
public import Witness.Barrier
/-! Two large aligned classes force adjacent profiles to agree. -/
@[expose] public section
noncomputable section
namespace Witness.Tower.Plan
open MeasureTheory Filter Set
variable {X : Type*} [MeasurableSpace X] {C : Clock X}
  {B : Plan C} {T : ℕ → Tile} {ε : ℕ → ℝ} {η : ℝ}

theorem target_estimate (hr : SpaceRoom C T ε η)
    {j : ℕ} {f : Point X → ℂ} (hf : B.Reads j f)
    {t : ℤ} {d n : ℕ} (he : (n : ℤ) = ((C.P j*d : ℕ) : ℤ)+t)
    (ha : Aligned (B.E j) (T j) (C.radix j) d) (z : ℂ) (δ : ℝ) :
    C.law.real (B.Target j t ∩ Bad (B.system T) f step 1 (2*δ)) ≤
      256 * C.law.real (Bad (B.system T) f (atTime n) z δ) := by
  obtain ⟨θ,I,J,hI,hJ,hi,hj⟩ := ha
  let D := B.Target j t ∩ Bad (B.system T) f step 1 (2*δ)
  let A := fun s => B.barrier T j f θ t s z δ
  have hd : MeasurableSet D := (B.target_meas j t).inter (bad_meas _
    (reads_meas hf) _ _ _)
  have hu : C.law.real D ≤ C.law.real (A 0 ∪ A 1) := by
    rw [← (B.shadow_preserves T θ t).measureReal_preimage hd.nullMeasurableSet]
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae

    filter_upwards [B.ae_live hr] with p hp
    rintro ⟨h1,h2⟩
    have hh := B.to_source T hp h1
    change 2*δ ≤ ‖f ((B.system T).act step (B.shadow T θ t p)) - 1*f (B.shadow T θ t p)‖ at h2
    rw [one_mul,B.shadow_step] at h2
    by_cases h0 : δ ≤ ‖f (B.shadow T θ t p)-z*f p‖
    · left
      exact ⟨hh,by simpa using h0⟩
    · right
      refine ⟨hh,?_⟩
      rw [Nat.cast_one]
      have hb := norm_sub_le_norm_sub_add_norm_sub
        (f (B.shadow T θ (t+1) p)) (z*f p) (f (B.shadow T θ t p))
      rw [norm_sub_rev (z*f p) (f (B.shadow T θ t p))] at hb
      linarith
  have h0 := barrier_mass T hr hf (s := 0) (by decide) he hI hi z δ
  have h1 := barrier_mass T hr hf (s := 1) (by decide) he hJ hj z δ
  apply le_trans (hu.trans (measureReal_union_le _ _))
  unfold A
  linarith
end Witness.Tower.Plan
