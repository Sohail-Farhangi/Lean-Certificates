module

public import PCoeff.WingBoth

/-! # The uniform interior condition at arbitrary observation scales -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Thread
open PMix.Tree PMix.Window Radial Radial.Plant LocalTest PMix.Rauzy PMix.Marker
open Return Suspend Tape Pressure Deck Peak PMix.Wedge
open Real (exp)
variable {k : ℕ} {π : Equiv.Perm (Fin k)} {S : Shining π} {K L T ρ : ℝ} {n : ℕ}

namespace Wings
variable (W : Wings S K L T n) {Y : ℤ → Box S} {s i : ℤ} {m j : ℕ}

open Matrix
open scoped Matrix
variable {v : Row S.base.dim}

variable {H : ℕ → Row S.base.dim} {o b e d a l : ℕ} {t B η : ℝ}

open PMix.Window.Gate
variable {x y z : Row S.base.dim} {c V β : ℝ}


theorem uniform (h : W.Joined Y) (hf : Junction Y) : Islands.Uniform (op S ∘ Y) := by
  intro B ζ hb hz
  obtain ⟨P,a,η,hp,ha,he,ht⟩ := W.joined_hits h hf hb
  obtain ⟨M,hm⟩ := eventually_atTop.mp ht
  obtain ⟨Q,hq,hr⟩ := ((eventually_ge_atTop P).and
    ((tendsto_natCast_atTop_atTop.const_mul_atTop hz).eventually
      (eventually_ge_atTop (P:ℝ)))).exists
  have hq' : 0 < Q := hp.trans_le hq
  refine ⟨a/(2*Q),η,by positivity,he,?_⟩
  filter_upwards [eventually_ge_atTop (M*Q),eventually_ge_atTop Q] with m hm' hq''
  intro j s H b hj hx hv hs t hu
  have h₁ := Nat.mul_div_le m Q
  have h₂ := (Nat.mul_le_mul_right (m/Q) hq).trans h₁
  have h₃ : P*(m/Q) ≤ j := by
    have h₄ := mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (m/Q) : (0:ℝ) ≤ (m/Q:ℕ))
    change (P:ℝ)*_ ≤ ζ*Q*_ at h₄
    rw [mul_assoc,← Nat.cast_mul Q] at h₄
    exact_mod_cast (h₄.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h₁) hz.le)).trans hj.le
  have hw := hm (m/Q) ((Nat.le_div_iff_mul_le hq').mpr hm') s H b j (j+m)
    h₃ (by omega) ⟨hx,hv,hs⟩ t hu
  apply lt_of_le_of_lt _ (hw.trans_le
    (Nat.cast_le.mpr (Islands.inc_hits _ _ _ le_rfl h₂)))
  have h₅ : (m:ℝ) ≤ 2*(Q:ℝ)*(m/Q:ℕ) := by exact_mod_cast (block_count hq' hq'').2
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_left h₅ ha.le).trans_eq
  ring

end Wings

end Thread

end PMix.Fixed
