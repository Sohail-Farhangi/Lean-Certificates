module

public import PCoeff.BackDecode
public import PCoeff.ConeAct

/-! # Closed reverse tiles in the full suspension chart -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Return
open PMix.Rauzy Pressure Matrix Finset Real
open scoped Matrix
variable {k N n m : ℕ} {r p : Rows (Fin k)} {A J l v : List (Arrow (Fin k))}

variable (C : Cut r A J)

open Radial Radial.Upper PMix.SectionMap
variable {x y z : Space k}

open PMix.Tree PMix.Tree.Branches
variable {a δ c : ℝ}

variable (M : Margin r A J a)

open Suspend PMix.Marker
variable (hs : Standard r) (hc : Clean (A++J))


def source (r : Rows (Fin k)) (A : List (Arrow (Fin k))) :=
  Suspend.act r A '' baseSet r

def reverseTile (w : Block r A J n) := Suspend.act r (A++spell w) '' baseSet r

include C hs

theorem source_base : source r A ⊆ baseSet r := by
  rintro _ ⟨x,hx,rfl⟩
  exact act_base C.left hs.1 hx

theorem tile_source (w : Block r A J n) : reverseTile w ⊆ source r A := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨t,ht,he⟩ := prior_skip C (List.ofFn w)
  change A ++ spell w = _ at he
  rw [he,Suspend.act_append ht C.left hs.1 hx]
  exact ⟨_,act_base ht hs.1 hx,rfl⟩

theorem reverse_range (w : Block r A J n) (hz : z ∈ source r A) :
    Suspend.act r (spell w) z ∈ source r A ∩ reverseTile w := by
  have h : Suspend.act r (spell w) z ∈ reverseTile w := by
    obtain ⟨u,hu,rfl⟩ := hz
    exact ⟨u,hu,Suspend.act_append C.left (C.loop w) hs.1 hu⟩
  exact ⟨tile_source C hs w h,h⟩

theorem reverse_add (u : Block r A J n) (w : Block r A J m) (hz : z ∈ source r A) :
    Suspend.act r (spell (Fin.append u w)) z =
      Suspend.act r (spell w) (Suspend.act r (spell u) z) := by
  rw [spell_append,Suspend.act_append (C.loop u) (C.loop w) hs.1 (source_base C hs hz)]

theorem reverse_inside (w : Block r A J n) : reverseTile w ⊆ baseSet r :=
  (tile_source C hs w).trans (source_base C hs)

end Return

end PMix.Fixed
