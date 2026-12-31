module

public import PCoeff.WingMemory
public import PCoeff.WingDouble

/-! # Height comparisons across a short overlap -/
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


theorem Trail.compare (hh : Trail Y s H b d) (hv : 1 ≤ V)
    (hs : ∀ (i : ℤ) (m : ℕ), Stretch (V^m) (prod Y i m))
    (hj : j ≤ d) (he : e ≤ d) (hg : j ≤ e+l) :
    total (H (b+j)) ≤ V^l * total (H (b+e)) := by
  rcases le_total e j with h|h
  · have h₀ := hh.span (e := e) (l := j-e) (by omega)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hv (show j-e ≤ l by omega)) h₀.pos.le)
    have h₁ := h₀.eq le_rfl
    rw [Nat.add_assoc,Nat.add_sub_of_le h] at h₁
    rw [h₁]
    exact (hs _ _).grows _ h₀.nn
  · have h₀ := hh.span (e := j) (l := e-j) (by omega)
    have h₁ := h₀.eq le_rfl
    rw [Nat.add_assoc,Nat.add_sub_of_le h] at h₁
    have h₂ : total (H (b+j)) ≤ total (H (b+e)) := by
      rw [h₁]
      obtain ⟨_,ha⟩ := prod_adm Y (s+j) (e-j)
      exact ha.inc h₀.nn
    exact h₂.trans (le_mul_of_one_le_left (h₀.pos.le.trans h₂) (one_le_pow₀ hv))

end Wings

end Thread

end PMix.Fixed
