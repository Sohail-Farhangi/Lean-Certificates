module

public import PCoeff.WingNear
public import PCoeff.WingDistant
public import PCoeff.IslandHit

/-! # One uniform estimate covering both wings and the central region -/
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


theorem joined_hits (h : W.Joined Y) (hf : Junction Y) (hb : 2 ≤ B) :
    ∃ (P : ℕ) (a η : ℝ), 0 < P ∧ 0 < a ∧ 0 < η ∧
      ∀ᶠ m : ℕ in atTop, ∀ (s : ℤ) (H : ℕ → Row S.base.dim) (b j d : ℕ),
        P*m ≤ j → j+P*m ≤ d → Trail Y s H b d →
        ∀ t ∈ band B (H (b+j)), a*m < ((hits H η t (b+j) (P*m)).card:ℝ) := by
  obtain ⟨Q,η,he,hn⟩ := W.nearby h hf hb (W.test.lag+2)
  let P := W.test.lag+2+Q
  refine ⟨P,W.test.test.a,min (W.test.test.η/2) η,by unfold P; omega,
    W.test.test.frac,lt_min (half_pos W.test.test.rad) he,?_⟩
  filter_upwards [W.distant h hb,hn] with m hm hq
  intro s H b j d hj hd ht t hu
  have hP : P*m = W.test.lag*m + 2*m + Q*m := by unfold P; ring
  by_cases hs : s+j+2*(m:ℤ) ≤ 0 ∨ ((W.test.lag*m:ℕ):ℤ) < s+j
  · apply (hm s H b j d (by omega) (by omega) ht hs t hu).trans_le
    exact Nat.cast_le.mpr (Islands.inc_hits _ _ _ (min_le_left ..) (by omega))
  have hL : W.test.test.a*m ≤ (m:ℝ) :=
    mul_le_of_le_one_left (Nat.cast_nonneg m) (by linarith [W.test.test.half])
  have hq' := hq s H b j d (by omega) (by omega) ht
    (by rw [add_mul]; omega) (by rw [add_mul]; omega) t hu
  apply (hL.trans_lt hq').trans_le
  exact Nat.cast_le.mpr (Islands.inc_hits _ _ _ (min_le_right ..) (by omega))

end Wings

end Thread

end PMix.Fixed
