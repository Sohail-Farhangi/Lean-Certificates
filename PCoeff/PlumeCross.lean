module

public import PCoeff.PlumeColumn

/-! # A crossing prefix has a usable transformed column -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

namespace Strand
open Mosaic Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

variable {R : ℝ}

variable {S : Finset (Fin k)}

open Radial
variable {α : Type*} {F₀ : Filter α} {b₀ u₀ : α → ℝ}

namespace Plume
open Cavity
variable {D : ProbeSpace k}

namespace Plan
variable (P : Plan k)

theorem good_column {f : Fin k → ℕ} {n : ℕ} (ht : 0 < t) (hu : t ≤ 1)
    (hf : f P.pivot = 0) (hj : f j ≤ n)
    (ha : D (Pi.single P.pivot 1) = 0 ∨ D (Pi.single P.pivot 1) = 1)
    (hb : D (Pi.single j 1) = 1) :
    ∃ l, f l ≤ n ∧ t ≤ |D (P.lift t (Pi.single l 1))| := by
  rcases ha with ha|ha
  · refine ⟨j,hj,?_⟩
    rw [P.clear_column ha hb,vertical]
    split
    · exact le_abs_self _
    exact hu.trans (le_abs_self _)
  refine ⟨P.pivot,hf.trans_le (Nat.zero_le _),?_⟩
  rw [P.pivot_column,map_smul,ha,smul_eq_mul,mul_one,abs_neg,abs_of_pos ht]

end Plan

end Plume

end Strand

end Hinge

end Prism
end PMix.Fixed
