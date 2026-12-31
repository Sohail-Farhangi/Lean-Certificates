module

public import PCoeff.WingEntrance
public import PCoeff.WingSafety
public import PCoeff.WingPoints

/-! # Reduction to a two-parameter central target and slab exclusion -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Thread
open PMix.Tree PMix.Window Radial Radial.Plant LocalTest PMix.Rauzy PMix.Marker
open Return Suspend Tape Pressure Deck Peak PMix.Wedge
open Real (exp)
variable {p : ℕ} {π : Equiv.Perm (Fin (p+2))} {S : Shining π} {K L T ρ : ℝ} {n : ℕ}

namespace Wings
variable (W : Wings S K L T n) {Y : ℤ → Box S} {s i : ℤ} {m j : ℕ}

open Matrix
open scoped Matrix
variable {v : Row S.base.dim}

open PMix.Lineage
variable {β c : ℝ} {x : Row S.base.dim}


def Exact (z : Box S) (x y : Space (p+2)) (u : ℝ) :=
  ∀ Y : ℤ → Box S, Y 0 = z → point S.cut S.standard Y 1 false = x →
    point S.cut S.standard Y 0 true = y → Central S.toChanneled u Y

def Avoid (z : Box S) (x y : Space (p+2)) (c β : ℝ) :=
  ∀ Y : ℤ → Box S, W.Joined Y → point S.cut S.standard Y 1 false = x →
    Guarded Y (entrance S z y) W.test.test.B c β

theorem reach (ht : 0 < T) (hc : 0 < c) (hb : 0 < β)
    (h : ∀ᶠ u in 𝓝[>] (0:ℝ), ∃ z : Box S, ∃ x ∈ W.points false, ∃ y ∈ W.points true,
      Exact z x y u ∧ W.Avoid z x y c β) : Reach S := by
  filter_upwards [h,W.safe_small] with u hu hs
  obtain ⟨z,x,hx,y,hy,he,hg⟩ := hu
  obtain ⟨Y,hY,hz,h₁,h₂⟩ := W.realize hx hy z
  have ha := anchor_entrance Y
  rw [hz,h₂] at ha
  exact ⟨Y,Nat.succ,fun _ ↦ Nat.lt_succ_self _,W.stable hY ht ha hc hb (hg Y hY h₁) _,
    he Y hz h₁ h₂,hs Y hY⟩

end Wings

end Thread

end PMix.Fixed
