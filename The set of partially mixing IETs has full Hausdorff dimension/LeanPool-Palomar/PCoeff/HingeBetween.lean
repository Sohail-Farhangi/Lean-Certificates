module

public import PCoeff.TwinCount
public import PCoeff.Predecessor
public import PCoeff.HingeLoop

/-! # Coordinates between two visits in the same block -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Dock
open PMix.Rauzy Return PMix.Marker Suspend Radial Matrix
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {A J l v t b : List (Arrow (Fin k))} {x y z : Space k}
  {g : Gaps r A J} {F G : Set (Space k × Space k)}

open Sector
variable {a : Space k × Space k} {P : Space k × Space k → ℝ}

open PMix.Fixed.Clock Traverse.Twins
variable {u d b' : ℝ} {i j o : Fin k}

open Prism.Hinge
variable {w : Fin k} {R δ : ℝ} {D E : Port r A J p}


namespace Port

theorem walk_between (he : E.start = D.start ++ v) : Walk p v p := by
  have hh := E.left
  rw [he] at hh
  obtain ⟨r',h₁,h₂⟩ := reverse_split hh
  rwa [(h₁.unique D.left rfl).2] at h₂

theorem front_between (C : Return.Cut r A J) (he : E.start = D.start ++ v)
    (hg : D.block = E.block) (hx : x ∈ raw (marked A J D.gap.val)) :
    Widths v (undo D.start x) (undo E.start x) := by
  have hm : D.gap = E.gap := congrFun hg 0
  rw [hm] at hx
  have ht := E.left.width_iff.mp (E.widths C hx)
  refine (walk_between he).width_iff.mpr ⟨ht.1,?_⟩
  have h := ht.2
  rw [he,product_append,← mulVec_mulVec] at h
  have hu := congrArg (undo D.start) h
  rw [cancel' D.left] at hu
  rwa [he]

theorem rear_between (C : Return.Cut r A J) (hs : Standard r)
    (he : E.start = D.start ++ v) (hz : z ∈ inlet r A) :
    product ℝ v *ᵥ undo E.start z ∈ Suspend.cone p := by
  have hl := walk_between he
  rw [he,undo_append D.left hl,cancel hl]
  exact undo_cone D.left hs.1 (source_base C hs (inlet_source hz)).1

end Port

end Dock
end PMix.Fixed
