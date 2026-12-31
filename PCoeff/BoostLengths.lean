module

public import PCoeff.BoostRisk

/-! # Exponential moment on every length with a bounded loss -/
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

open Real

theorem Fast.all_lengths {T : ℝ} (h : Wide A δ) (ht : 0 < T) (hf : Fast A δ T P) :
    ∃ θ C : ℝ, 0 < θ ∧ ∀ (n j : ℕ) (x : Flag k δ),
      risk P A θ j n x ≤ exp (C - θ * (n*T/4)) := by
  obtain ⟨m,θ,hm,hθ,hs⟩ := Fast.moment P h ht hf
  obtain ⟨B,hB,hb⟩ := increment_bound h.adm
  let C := θ * (m*B) + θ * (m*T/4)
  refine ⟨θ,C,hθ,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < m
    · intro j x
      apply le_trans _ (P.iid.const j n _).le
      apply Trials.mono
      intro w hw
      apply exp_le_exp.mpr
      have hx := (neg_le_abs (increment (multiply A w) x)).trans (hb w x)
      rw [hw] at hx
      have hnm : (n:ℝ) ≤ m := by exact_mod_cast hn.le
      have hv := mul_le_mul_of_nonneg_left (hx.trans
        (mul_le_mul_of_nonneg_right hnm hB)) hθ.le
      have hg := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hnm ht.le) hθ.le
      unfold C
      linarith only [hv,hg]
    have hr := risk_add P h (ih (n-m) (by omega)) (m := m)
      (b := -θ*(m*T/4)) hs
    rw [Nat.sub_add_cancel (le_of_not_gt hn),Nat.cast_sub (le_of_not_gt hn)] at hr
    convert hr using 4
    ring

end PMix.Fixed.Boost
