module

public import PCoeff.Future

/-! # The width over a finite block, including both endpoints -/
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


theorem future_travel (ξ : Tape.Path (Gaps r A J)) (s : ℤ) :
    Travel r A J (fun i ↦ ξ (s+i)) (fun i ↦ future C ξ (s+i)) := by
  refine ⟨fun i ↦ future_base C _ _,fun i ↦ ?_⟩
  simpa only [Nat.cast_add,Nat.cast_one,add_assoc] using future_step C ξ (s+i)

theorem future_word (ξ : Tape.Path (Gaps r A J)) (s : ℤ) (n : ℕ) :
    widthMap (part ξ s n) (future C ξ (s+n)) = future C ξ s := by
  have he : tail (fun i : ℕ ↦ ξ (s+i)) 0 n = part ξ s n := by
    funext i; simp [tail,part]
  simpa only [Nat.cast_zero,add_zero,zero_add,he,widthMap] using
    (future_travel C ξ s).read C 0 n

theorem future_tile (ξ : Tape.Path (Gaps r A J)) (s : ℤ) (n : ℕ) :
    future C ξ s ∈ tile (part ξ s n) := by
  rw [← C.proj]
  exact ⟨_,future_base C ξ (s+n),future_word C ξ s n⟩

end Return

end PMix.Fixed
