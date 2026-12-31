module

public import PCoeff.TapeMove
public import PCoeff.Detector
public import PCoeff.PlantSafe
public import PCoeff.PlantPatch

/-! # Safe blocks and translated exceptional histories -/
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

open Radial.Plant Beds
variable {a₀ : ℝ} {Y Z : ℤ → Bundle (Gaps r A J)} (H : Detector r A J)


def Clear (a₀ : ℝ) (Y : ℤ → Bundle (Gaps r A J)) :=
  ∀ i, ¬ (window C hs H a₀).hit (unroll Y) i

theorem unroll_safe (h : ∀ i, Y i ∈ Plant.safe (window C hs H a₀)) :
    Clear C hs H a₀ Y := by
  intro i
  obtain ⟨l,b,rfl⟩ := read_exists Y i
  exact h l (unroll Y) (seam Y l) (unroll_read Y l) b.val b.isLt

theorem future_move (ξ : Tape.Path (Gaps r A J)) (i t : ℤ) :
    future C (fun j ↦ ξ (i+j)) t = future C ξ (i+t) := by
  simp [future,add_assoc]

theorem unroll_clear_move (h : Clear C hs H a₀ Y) (i : ℤ) :
    Clear C hs H a₀ (fun j ↦ Y (i+j)) := by
  intro t
  have he : unroll (fun j ↦ Y (i+j)) = fun j ↦ unroll Y (seam Y i+j) :=
    funext (unroll_move Y i)
  rw [he]
  simp only [window,future_move,past_move,← add_assoc]
  exact h (seam Y i+t)

end Return

end PMix.Fixed
