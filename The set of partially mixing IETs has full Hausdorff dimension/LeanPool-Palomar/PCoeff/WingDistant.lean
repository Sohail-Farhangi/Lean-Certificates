module

public import PCoeff.WingPrepared
public import PCoeff.WingEnter

/-! # Hit counts on windows separated from the exceptional symbol -/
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


theorem distant (h : W.Joined Y) (hB : 2 ≤ B) :
    ∀ᶠ m : ℕ in atTop, ∀ (s : ℤ) (H : ℕ → Row S.base.dim) (b j d : ℕ),
    W.test.lag*m ≤ j → j+2*m ≤ d → Trail Y s H b d →
    (s+j+2*(m:ℤ) ≤ 0 ∨ ((W.test.lag*m:ℕ):ℤ) < s+j) →
    ∀ t ∈ band B (H (b+j)),
      W.test.test.a*m < ((hits H (W.test.test.η/2) t (b+j) (2*m)).card:ℝ) := by
  filter_upwards [W.enter h hB,W.prepared h] with m hm hp
  intro s H b j d hj hd hh hs t ht
  obtain ⟨e,he,hf⟩ := hm (s+j) H (b+j)
    (by unfold Ordinary; omega)
    (hh.span (by omega)) t ht
  let r := j+e-W.test.lag*m
  have hr : b + r + W.test.lag*m = b+j+e := by unfold r; omega
  have ho : Ordinary (s+r) (W.test.lag*m+m) := by
    unfold Ordinary
    omega
  have hu := hp (s+r) H (b+r) ho (hh.span (by omega)) t (by rwa [hr])
  rw [hr] at hu
  apply hu.trans_le
  exact Nat.cast_le.mpr (by
    have := Gate.hits_move H (W.test.test.η/2) t (u := b+j+e) (l := m) (b := b+j)
      (n := 2*m) (d := 0) (by omega) (by omega)
    omega)

end Wings

end Thread

end PMix.Fixed
