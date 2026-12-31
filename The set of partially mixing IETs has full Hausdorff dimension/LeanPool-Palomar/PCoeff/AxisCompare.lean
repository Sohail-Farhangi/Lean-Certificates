module

public import PCoeff.AxisSign
public import PCoeff.AxisLogic

/-! # Polynomial comparisons stabilize in every clear slice -/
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


namespace Axis
open Real
variable {η K : ℝ} {m n : ℕ} {a₁ t₁ : ℝ → ℝ}

variable {l r : ℕ × ℕ} {f g : ℝ → ℝ} {U V : ℝ → Prop}

variable (sl : Slice K η)
include sl

theorem Slice.le (hf : Poly K η f) (hg : Poly K η g) : Settled (fun u ↦ f u ≤ g u) := by
  rcases sl.sign (hf.sub hg) with h|h|h
  · exact fixed_true (h.mono fun _ hu ↦ (sub_nonpos.mp hu.le))
  · exact fixed_true (h.mono fun _ hu ↦ (sub_nonpos.mp hu.le))
  exact fixed_false (h.mono fun _ hu ↦ not_le.mpr (sub_pos.mp hu))

theorem Slice.lt (hf : Poly K η f) (hg : Poly K η g) : Settled (fun u ↦ f u < g u) :=
  (sl.le hg hf).not.congr (Eventually.of_forall fun _ ↦ not_le)

theorem Slice.eq (hf : Poly K η f) (hg : Poly K η g) : Settled (fun u ↦ f u = g u) :=
  ((sl.le hf hg).and (sl.le hg hf)).congr (Eventually.of_forall fun _ ↦ le_antisymm_iff.symm)

theorem Slice.min (hf : Poly K η f) (hg : Poly K η g) :
    Poly K η (fun u ↦ min (f u) (g u)) := by
  rcases (sl.le hf hg).resolve with h|h
  · exact hf.congr (h.mono fun _ he ↦ (min_eq_left he).symm)
  exact hg.congr (h.mono fun _ he ↦ (min_eq_right (le_of_not_ge he)).symm)

theorem Slice.max (hf : Poly K η f) (hg : Poly K η g) :
    Poly K η (fun u ↦ max (f u) (g u)) := by
  rcases (sl.le hf hg).resolve with h|h
  · exact hg.congr (h.mono fun _ he ↦ (max_eq_right he).symm)
  exact hf.congr (h.mono fun _ he ↦ (max_eq_left (le_of_not_ge he)).symm)

theorem Slice.abs (hf : Poly K η f) : Poly K η (fun u ↦ |f u|) := by
  simp only [abs_eq_max_neg]
  exact sl.max hf hf.neg

end Axis

end Strand

end Hinge

end Prism
end PMix.Fixed
