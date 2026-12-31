module

public import PCoeff.GlowCrowded

/-! # The losing suffix must contain a width above every logarithmic floor -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

namespace Strand
open Mosaic PMix.Fixed.Prism.Hinge.Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

variable {R : ℝ}

variable {S : Finset (Fin k)}

open Radial
variable {α : Type*} {F₀ : Filter α} {b₀ u₀ : α → ℝ}

open Dock Return PMix.Marker
variable {δ : ℝ} {Y₀ : ℝ → Set (Joint k)}

open Shape
variable {β : Bool} {Q : ℝ}

namespace Gate
open Sector Traverse.Twins
variable {E J : List (Arrow (Fin k))}

open Dusk
variable {D b₁ : ℝ}

open Plume
variable {P : Plan k} {η K : ℝ} {F : ℝ → Set (Joint k)}


namespace Rime
variable {N₀ : ℕ}


def depth (N : ℕ) (u : ℝ) := Hinge.size u ^ N * u

def Open (w : Fin k) (C : List (Fin k)) (N : ℕ) (u : ℝ) (x : Space k) :=
  ∃ m ∈ C, depth N u*x w < x m

theorem meas (w : Fin k) (C : List (Fin k)) (N : ℕ) (u : ℝ) :
    MeasurableSet {x | Open w C N u x} := by
  simp only [Open,ofPred_exists]
  refine MeasurableSet.iUnion fun m ↦ ?_
  by_cases hm : m ∈ C
  · simp only [hm,true_and]
    exact measurableSet_lt (measurable_const.mul (measurable_pi_apply _)) (measurable_pi_apply _)
  simp [hm]

theorem scale_iff (hs : 0 < s) :
    Open w C N₀ u (s • x) ↔ Open w C N₀ u x := by
  simp only [Open,Pi.smul_apply,smul_eq_mul,mul_left_comm (depth N₀ u) s,
    mul_lt_mul_iff_right₀ hs]

end Rime
end Gate
end Strand
end Hinge
end Prism
end PMix.Fixed
