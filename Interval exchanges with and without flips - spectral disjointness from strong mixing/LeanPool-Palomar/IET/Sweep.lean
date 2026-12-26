module
public import IET.LiveSmall
public import IET.Regular
public import IET.CoefficientRecurrence

/-! # A finite system of shrinking transversals without a minimality assumption -/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology Interval
namespace IET
noncomputable section

variable {a b x ε : ℝ} {T : ℝ → ℝ} {F : Set ℝ} {μ : Measure ℝ}

theorem no_drift (u : ℕ → ℝ) (hb : ∀ n, u n ∈ Ioo a b)
    (hd : ∀ n, u (n+1) - u n = u 1 - u 0) : u 1 = u 0 := by
  have hh (n : ℕ) : u n = u 0 + n * (u 1 - u 0) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      linarith [hd n]
  rcases lt_trichotomy (u 1) (u 0) with hl | he | hg
  · obtain ⟨n, hn⟩ := exists_nat_gt ((u 0 - a) / (u 0 - u 1))
    have he := (div_lt_iff₀ (sub_pos.mpr hl)).mp hn
    linarith [hh n, (hb n).1]
  · exact he
  · obtain ⟨n, hn⟩ := exists_nat_gt ((b - u 0) / (u 1 - u 0))
    have he := (div_lt_iff₀ (sub_pos.mpr hg)).mp hn
    linarith [hh n, (hb n).2]

theorem hit_cut (ho : ∀ z ∈ Ioo a b, z ∉ F → ∃ d : ℝ, ∀ᶠ y in 𝓝 z, T y = y + d)
    (hb : ∀ n : ℕ, T^[n] x ∈ Ioo a b) {k : ℕ} (hk : T^[k] x ≠ x)
    (hd : dist (T^[k] x) x < ε) :
    ∃ c ∈ F, ∃ i : ℕ, dist (T^[i] x) c < ε := by
  by_contra! he
  have hh (n : ℕ) : T^[n+k] x - T^[n] x = T^[k] x - x := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hsub : ∀ z ∈ [[T^[n] x, T^[n+k] x]], Regular a b T z := by
        intro z hz
        have hm : z ∈ Ioo a b := by
          rcases mem_uIcc.mp hz with h|h
          · exact ⟨(hb n).1.trans_le h.1, h.2.trans_lt (hb _).2⟩
          · exact ⟨(hb _).1.trans_le h.1, h.2.trans_lt (hb n).2⟩
        refine ⟨hm, ho z hm fun hz' => ?_⟩
        have hin := he z hz' n
        rw [Real.dist_eq, abs_lt] at hd
        rw [Real.dist_eq, le_abs] at hin
        rcases mem_uIcc.mp hz with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rcases hin with h|h <;> linarith
      have hdiff := Regular.const isPreconnected_uIcc hsub left_mem_uIcc right_mem_uIcc
      rw [show n+1+k = n+k+1 by omega, Function.iterate_succ_apply', Function.iterate_succ_apply']
      linarith
  let u (n : ℕ) := T^[n*k] x
  have hd' (n : ℕ) : u (n+1) - u n = u 1 - u 0 := by
    simp only [u, Nat.add_mul, Nat.one_mul, Nat.zero_mul, Function.iterate_zero_apply]
    exact hh (n*k)
  apply hk
  simpa [u] using no_drift u (fun _ => hb _) hd'

theorem Live.sweep [IsFiniteMeasure μ] {ht : MeasurePreserving T μ μ}
    {f : Lp ℂ 2 μ} (hl : Live ht f)
    (ho : ∀ z ∈ Ioo a b, z ∉ F → ∃ d : ℝ, ∀ᶠ y in 𝓝 z, T y = y + d)
    (hm : ∀ᵐ x ∂μ, x ∈ Ioo a b) (hε : 0 < ε) :
    ∀ᵐ x ∂μ, ∃ c ∈ F, ∃ i : ℕ, dist (T^[i] x) c < ε := by
  have hb (n : ℕ) := (ht.iterate n).quasiMeasurePreserving.ae hm
  filter_upwards [ae_all_iff.mpr hb, hl.aperiodic, Coefficient.revisits_ae ht
    MeasurableSet.univ (measurable_id (α := ℝ))] with x hx hn hr
  have h := hr 0 (mem_univ x) (Metric.ball x ε) (Metric.ball_mem_nhds x hε)
  obtain ⟨k, hk, _, hd⟩ := frequently_atTop.mp h 1
  exact hit_cut ho hx (hn k hk) hd

end
end IET
