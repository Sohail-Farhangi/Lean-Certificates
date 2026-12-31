module

public import PMix.TransferBand

/-! # A linear bound in every compact frequency annulus -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Tree Matrix Filter Topology Real
open scoped Matrix
namespace PMix.Window

variable {k : ℕ} {ι : Type*} {A : ι → Square k} {h : Row k} {δ : ℝ}
    {ω : ℕ → ι} {D : Settings A}

theorem Regular.windows (r : Regular D δ h ω) (a b : ℝ) (ha : 0 < a) :
    ∃ d : ℕ, ∀ᶠ n : ℕ in atTop, ∀ s ≥ d, ∀ t : ℝ, a ≤ scale (height A h ω) t s →
      scale (height A h ω) t s ≤ b →
      (D.a/2)*n < ((hits (height A h ω) D.η t s n).card:ℝ) := by
  obtain ⟨d,hd⟩ := r.transfer a b ha
  obtain ⟨N,hN⟩ := eventually_atTop.mp r.bands
  have hp := D.frac
  have hl : ∀ᶠ n : ℕ in atTop, (D.a+1)*d ≤ (D.a/2)*n :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : 0 < D.a/2)).eventually
      (eventually_ge_atTop _)
  refine ⟨d,?_⟩
  filter_upwards [eventually_ge_atTop (N+d),hl] with n hn hn'
  intro s hs t ht hu
  obtain ⟨l,hi,hj,he⟩ := hd s hs t ht hu
  have hh := hN (n-d) (by omega) l t he
  rw [Nat.cast_sub (show d ≤ n by omega)] at hh
  have hle := Nat.cast_le (α := ℝ) |>.mpr
    (hits_shift (height A h ω) D.η t (n := n) hi hj)
  rw [Nat.cast_add] at hle
  linarith only [hh,hn',hle]

theorem Regular.initial_compact (r : Regular D δ h ω) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Icc ε (1-ε),
      D.a*n < ((hits (height A h ω) D.η t 0 n).card:ℝ) := by
  have hl : Tendsto (fun n : ℕ ↦ exp (-D.a*n)) atTop (𝓝 0) := by
    simp_rw [mul_comm (-D.a),exp_nat_mul]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos _).le
      (exp_lt_one_iff.mpr (neg_neg_of_pos D.frac))
  filter_upwards [r.initial,hl.eventually (gt_mem_nhds he)] with n hn hn'
  intro t ht
  exact hn _ ⟨hn'.le.trans ht.1,ht.2.trans (sub_le_sub_left hn'.le _)⟩

end PMix.Window
