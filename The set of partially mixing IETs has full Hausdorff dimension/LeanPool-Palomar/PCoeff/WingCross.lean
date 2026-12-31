module

public import PCoeff.WingDouble
public import PCoeff.WingRange

/-! # A first crossing cannot skip a bounded-stretch band -/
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


theorem step_bound (h : W.Joined Y) (hi : i ≠ 0) :
    Stretch W.test.test.B (op S (Y i)) := by
  obtain ⟨a,ha⟩ := W.away_center h hi
  rw [← ha]
  exact W.test.test.stretch a

theorem crossing (h : W.Joined Y) (ho : Ordinary s m) (hh : Trail Y s H b m)
    (hl : 1/(2*W.test.test.B) ≤ |t| * total (H (b+m))) (hu : |t| * total (H b) ≤ 1/2) :
    ∃ e ≤ m, t ∈ band W.test.test.B (H (b+e)) := by
  classical
  let D := W.test.test.B
  have hex : ∃ e : ℕ, 1/(2*D) ≤ |t| * total (H (b+e)) := ⟨m,hl⟩
  let e := Nat.find hex
  have he : e ≤ m := Nat.find_min' hex hl
  refine ⟨e,he,Nat.find_spec hex,?_⟩
  by_cases he0 : e = 0
  · simpa [he0] using hu
  have hsmall : |t| * total (H (b+(e-1))) < 1/(2*D) :=
    lt_of_not_ge (Nat.find_min hex (show e-1 < e by omega))
  have hne : s + ((e-1:ℕ):ℤ) ≠ 0 := by unfold Ordinary at ho; omega
  have hs := W.step_bound h hne
  rw [show b+e = b+(e-1)+1 by omega,hh.step (e-1) (by omega)]
  have hx := (hh.span (e := e-1) (l := 1) (by omega)).nn
  apply (mul_le_mul_of_nonneg_left (hs.grows _ hx) (abs_nonneg t)).trans
  rw [mul_left_comm]
  apply (mul_le_mul_of_nonneg_left hsmall.le hs.pos.le).trans
  have hp : 0 < D := hs.pos
  change D*(1/(2*D)) ≤ 1/2
  field_simp
  norm_num

end Wings

end Thread

end PMix.Fixed
