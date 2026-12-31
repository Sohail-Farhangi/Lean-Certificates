module

public import PMix.TowerLoss
public import PMix.SuperLog
public import Mathlib.Order.Filter.AtTopBot.Field

/-! # Vanishing of every fixed-stage tower row -/

@[expose] public section
noncomputable section
open Filter
open scoped Topology
namespace PMix.Tower

variable {A ι : Type*} [Fintype ι]
  {F : ℕ → A → ι → ℂ} {bad : ℕ → Prop} {p K : ℕ} {τ b ω : ℝ}

theorem violations_tail (p : ℕ) (h : Tendsto (fun n ↦ violations bad 0 n) atTop atTop) :
    Tendsto (fun n ↦ violations bad p n) atTop atTop := by
  apply tendsto_atTop.mpr
  intro B
  filter_upwards [h.eventually (eventually_ge_atTop (p+B))] with n hn
  have hc := violations_skip bad 0 n p
  rw [zero_add] at hc
  exact Nat.le_of_add_le_add_left (hn.trans hc)

theorem violations_of_superLog {I : Type*} {cnt : I → ℕ → ℕ} (h : Schedule.SuperLog cnt)
    (i : I) (he : ∀ n, cnt i n = violations bad 0 n) :
    Tendsto (fun n ↦ violations bad 0 n) atTop atTop := by
  obtain ⟨N,hN⟩ := h 1 one_pos
  apply tendsto_atTop.mpr
  intro B
  have hl := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop N,hl.eventually (eventually_ge_atTop (B:ℝ))] with n hn hb
  have hc := hN n hn i
  rw [one_mul,he] at hc
  exact Nat.cast_le.mp (hb.trans hc)

theorem Factors.decay (H : Factors F bad p K ω τ b)
    (hc : Tendsto (fun n ↦ violations bad 0 n) atTop atTop)
    {R : ℝ} (hr : 0 ≤ R) (h : AllRows F p R) :
    ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 0) ∧ ∀ᶠ n in atTop, AllRows F n (u n) := by
  let q := 4*b*τ^2
  let a := fun n ↦ q/K * violations bad p n
  have hq : 0 < q/K := div_pos
    (mul_pos (mul_pos (by norm_num) H.weight) (pow_pos H.τ_pos 2)) (Nat.cast_pos.mpr H.K_pos)
  have ha : Tendsto a atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp (violations_tail p hc)).const_mul_atTop hq
  have hb : Tendsto (fun n ↦ q - a n) atTop atBot := by
    apply tendsto_atBot.mpr
    intro L
    filter_upwards [ha.eventually (eventually_ge_atTop (q-L))] with n hn
    exact sub_le_comm.mp hn
  refine ⟨fun n ↦ Real.exp (q - a n) * R, ?_, ?_⟩
  · simpa only [Function.comp_apply,zero_mul] using (Real.tendsto_exp_atBot.comp hb).mul_const R
  filter_upwards [eventually_ge_atTop p] with n hn
  exact H.loss le_rfl hn hr h

end PMix.Tower
