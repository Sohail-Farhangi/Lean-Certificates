module

public import PCoeff.RearTile

/-! # The suspension coordinate read from the infinite past -/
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


include C hs in
theorem rear_exists (ξ : Tape.Path (Gaps r A J)) (s : ℤ) :
    ∃ y, ∀ n, y ∈ reverseTile (rearWord ξ s n) := by
  have : NeZero k := C.ne
  let T := fun n ↦ reverseTile (rearWord ξ s n)
  have h (n : ℕ) : T (n+1) ⊆ T n := by
    unfold T
    rw [Nat.add_comm n 1,rear_add]
    exact rear_drop C hs _ _
  obtain ⟨y,hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed T h
    (fun _ ↦ hs.base_nonempty.image _) (rear_compact C hs _)
    (fun _ ↦ (rear_compact C hs _).isClosed)
  exact ⟨y,Set.mem_iInter.mp hy⟩

def pastAt (C : Cut r A J) (hs : Standard r) (ξ : Tape.Path (Gaps r A J)) (s : ℤ) :=
  (rear_exists C hs ξ s).choose

theorem past_tile (ξ : Tape.Path (Gaps r A J)) (s : ℤ) (n : ℕ) :
    pastAt C hs ξ s ∈ reverseTile (rearWord ξ s n) :=
  (rear_exists C hs ξ s).choose_spec n

theorem past_source (ξ : Tape.Path (Gaps r A J)) (s : ℤ) :
    pastAt C hs ξ s ∈ source r A :=
  tile_source C hs _ (past_tile C hs ξ s 0)

end Return

end PMix.Fixed
