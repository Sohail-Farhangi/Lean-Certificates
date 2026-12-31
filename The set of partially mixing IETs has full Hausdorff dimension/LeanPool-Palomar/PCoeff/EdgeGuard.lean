module

public import PCoeff.EdgeAlign
public import PCoeff.Alternative
public import PCoeff.TravelWidth

/-! # From a uniform split score to a forced alignment on an entire word -/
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

open PMix.Fixed.Clock
variable {d : ℝ}

open Edge PMix.Fixed.Clock.Score
variable {B u b : ℝ} {f : Space k} {w : Block r A J n}


variable {j : ℕ}

include C hs

theorem guard_split (w : Block r A J n) (c : Block r A J m) (v : Block r A J j)
    (hb : 0 < b) (hu : 1-u < b) (hB : b + toll A n ≤ B)
    (hh : ∀ x ∈ tile v, ∀ y ∈ reverseTile w, Above r (widthMap c x) y f B) :
    guard u (Fin.append (Fin.append w c) v) := by
  let D := (finite_eligible hs (product ℝ (spell w) *ᵥ f)).toFinset
  refine ⟨b,hu,hb,D,fun x hx z hz t ht ↦ ?_⟩
  rw [← C.proj] at hx
  obtain ⟨y,hy,rfl⟩ := hx
  have hv := width_apply C v hy
  have hw := width_apply C c hv.1
  change Aligned r (t • widthMap (Fin.append (Fin.append w c) v) y) (height r z) D b
  rw [width_append C _ _ hy,width_append C _ _ hv.1]
  exact high_align C hs w (slice_normal C hw.1) hz
    (hh _ hv.2 _ (reverse_range C hs w hz).2) hb hB
    (fun _ ↦ Set.Finite.mem_toFinset _) t ht

end Return

end PMix.Fixed
