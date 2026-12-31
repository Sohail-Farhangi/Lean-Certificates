module

public import PCoeff.WingJunction
public import PCoeff.WingAnchored
public import PCoeff.WingSparse

/-! # Avoiding the normals forces many hits at the junction -/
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


theorem junction (h : W.Joined Y) (ha : Anchored Y x) (hc : 0 < c) (hb : 0 < β)
    (hg : Guarded Y x W.test.test.B c β) : Junction Y := by
  let a := min c (β/2)
  have hp : 0 < a := lt_min hc (half_pos hb)
  have hl : a < β := (min_le_right ..).trans_lt (half_lt_self hb)
  obtain ⟨η,he,hs⟩ := exists_step_radius _ W.test.test.two
  obtain ⟨r,hr,hf⟩ := W.anchored_near h ha
  refine ⟨r,a,η,hr,hp,he,?_⟩
  filter_upwards [hf,hg,beat (4 * total x) hl] with m hm hn hq
  intro H b hh t ht hu
  have h₁ := hm H b ⟨hh.nn,hh.pos,fun i hi ↦ hh.step _ (by omega)⟩
  have h₂ : Trail Y 1 H (b+r*m) m := by
    simpa only [sub_add_cancel] using hh.span (e := r*m) (l := m) le_rfl
  apply lt_of_not_ge
  intro hj
  obtain ⟨v,hv,hw⟩ := W.sparse_dot h h₂ hc hp.le (min_le_left ..) hs ha.pos ht hu h₁ hj
  exact hq.not_ge ((hn _ hv).trans hw)

end Wings

end Thread

end PMix.Fixed
