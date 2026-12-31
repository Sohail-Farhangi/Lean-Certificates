module

public import PCoeff.WingTrail

/-! # Doubling and uniform bounds for finite height trajectories -/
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


theorem Trail.sub (h : Trail Y s H b d) (hu : b ≤ o) (hl : o+l ≤ b+d)
    (hs : i = s + (o:ℤ) - b) : Trail Y i H o l := by
  have he := h.span (e := o-b) (l := l) (by omega)
  rwa [show s + ((o-b:ℕ):ℤ) = i by omega,show b+(o-b) = o by omega] at he

theorem Trail.double (h : Trail Y s H b d) (hj : j < d) :
    2 * total (H (b+j)) ≤ total (H (b+j+1)) := by
  obtain ⟨_,ha⟩ := all_growth S
  have hx := (h.span (e := j) (l := 1) hj).nn
  rw [h.step j hj,total_vec,mul_comm,show total (H (b+j)) = ∑ i, H (b+j) i from rfl,
    Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (ha.grows _ i) (hx i)

theorem Trail.pow (h : Trail Y s H b d) (hj : j ≤ d) :
    2^j * total (H b) ≤ total (H (b+j)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',mul_assoc,← Nat.add_assoc]
    exact (mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num)).trans (h.double hj)

end Wings

end Thread

end PMix.Fixed
