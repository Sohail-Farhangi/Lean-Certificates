module

public import PCoeff.FixedLeading

/-! # Removing letters that always trigger a hit -/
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

open Tape
variable {ξ ζ : Tape.Path (Gaps r A J)} {s t : ℤ}

open Sector
variable {U V : Set (Space k)}

open Rare
variable {b : ℝ} {w : Block r A J n}

variable (H : Detector r A J) {u ρ κ : ℝ}


def universalAt (u : ℝ) : Set (Block r A J 1) :=
  {c | ∀ x ∈ slice J, ∀ y ∈ source r A, H u (c 0) x y}

def Secondary : Prop :=
  Tendsto (fun u ↦ (gauge C M).mass (universalAt H u) k / scale k u) (𝓝[>] 0) atTop

theorem keeps_universal (u : ℝ) (n : ℕ) :
    (window C hs H u).safe n ⊆ keep (universalAt H u) n := by
  intro w hw i hi hj
  obtain ⟨ξ,rfl⟩ := part_surj 0 w
  exact hw ξ 0 (fun _ ↦ rfl) i hi
    (hj _ (future_base C ξ _) _ (past_source C hs ξ _))

include hc in
theorem fixed_secondary (B : Boundary C M (window C hs H)) (hk : 4 ≤ k)
    (h : Secondary C M H) :
    ∀ t : ℝ, 0 < t → (sectionOf C M _ B).belowOne t := by
  obtain ⟨V⟩ := volume_law C M hs hc H
  intro t ht
  exact @Section.discard k t (sectionOf C M _ B)
    (inferInstance : MeasurableSpace (Tape.Path (Gaps r A J))) (tapeLaw r A J)
    (tape_one C hs hc) hk V (universalAt H)
    (Eventually.of_forall fun u i ↦ meas_event i _) h
    (Eventually.of_forall (keeps_universal C hs H)) ht

end Return

end PMix.Fixed
