module

public import PMix.OrbitPowers
public import PMix.OrbitUnit
public import PMix.OrbitConcentrate

/-! # One bounded power has small mean distance to one -/
@[expose] public section
noncomputable section
namespace PMix.Twist
open MeasureTheory Filter Set PMix.Components PMix.Sectors
open scoped Topology
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {m : Measure X} {ν : Measure (X × X)} {T : Motion X}


variable [IsProbabilityMeasure m] {f : X → ℂ}

theorem powered_mean (hf : Measurable f) (hb : ∀ x, ‖f x‖ = 1)
    {c : ℂ} (hc : ‖c‖ = 1) (k : ℕ) :
    (∫ x, ‖f x ^ k - 1‖ ∂m) ≤ (k:ℝ) * (∫ x, ‖f x - c‖ ∂m) + ‖c^k-1‖ := by
  have hi : Integrable (fun x ↦ ‖f x-c‖) m :=
    ((test_int hf (fun x ↦ (hb x).le)).sub (integrable_const _)).norm
  have hk : Integrable (fun x ↦ ‖f x ^ k - 1‖) m :=
    ((test_int (hf.pow_const k) (fun x ↦ by rw [norm_pow,hb,one_pow])).sub
      (integrable_const _)).norm
  have ht : (∫ x, ‖f x ^ k - 1‖ ∂m) ≤ ∫ x, (k:ℝ)*‖f x-c‖ + ‖c^k-1‖ ∂m :=
    integral_mono hk ((hi.const_mul _).add (integrable_const _)) fun x ↦
      (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
        (add_le_add (power_bound (hb x) hc k) le_rfl)
  rwa [integral_add (hi.const_mul _) (integrable_const _),integral_const_mul,integral_const,
    probReal_univ,one_smul] at ht

theorem powered_constant (hm : ∀ t, MeasurePreserving (T.move t) m m)
    (he : ErgodicLaw (fun t ↦ ⇑(T.move t)) m) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∃ d > 0, ∀ f : X → ℂ, Measurable f → (∀ x, ‖f x‖ = 1) →
      (∀ t, variation m T f t ≤ d) →
      ∃ k : ℕ, 0 < k ∧ k ≤ N ∧ (∫ x, ‖f x ^ k - 1‖ ∂m) < ε := by
  obtain ⟨N,hN⟩ := uniform_power (half_pos hε)
  obtain ⟨d,hd,h⟩ := nearly_constant hm he
    (show 0 < ε/2/((N:ℝ)+1) by positivity)
  refine ⟨N,d,hd,?_⟩
  intro f hf hb hu
  obtain ⟨c,hc,h₀⟩ := h f hf hb hu
  obtain ⟨k,hk,hkn,hv⟩ := hN c hc
  refine ⟨k,hk,hkn,(powered_mean hf hb hc k).trans_lt ?_⟩
  rw [lt_div_iff₀ (by positivity),mul_comm] at h₀
  have ha : (k:ℝ) ≤ N+1 := by exact_mod_cast hkn.trans (Nat.le_succ N)
  linarith only [mul_le_mul_of_nonneg_right ha
    (show 0 ≤ ∫ x, ‖f x-c‖ ∂m from integral_nonneg (fun _ ↦ norm_nonneg _)),h₀,hv]

end PMix.Twist
