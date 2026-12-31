module

public import PCoeff.GateRate
public import PCoeff.AxisBasic

/-! # Facts about interior logarithmic directions -/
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



structure Ray (K η : ℝ) : Prop where
  one : 1 ≤ K
  lo : 0 < η
  hi : η < 1

theorem ray (hK : 1 ≤ K) (hη : η ∈ Ico (0:ℝ) 1) (he : Axis.Clear η) : Ray K η := by
  refine ⟨hK,hη.1.lt_of_ne ?_,hη.2⟩
  intro h
  have hh : ((0,0) : ℕ × ℕ) = (0,1) := he (by simp [Axis.degree,← h])
  simp at hh

namespace Ray
variable (r : Ray K η)
include r

theorem pos : 0 < K := zero_lt_one.trans_le r.one

theorem small : Tendsto (Axis.width η) (𝓝[>] 0) (𝓝 0) :=
  (Axis.width_rate r.lo.le).zero (sub_neg.mpr r.hi)

theorem tiny : Tendsto (Axis.tilt K η) (𝓝[>] 0) (𝓝 0) :=
  (Axis.tilt_rate r.pos r.lo.le).zero (neg_lt_zero.mpr r.lo)

theorem rel : Tendsto (fun u ↦ u / Axis.width η u) (𝓝[>] 0) (𝓝 0) := by
  refine ((Axis.tilt_rate (K:=1) one_pos r.lo.le).zero (neg_lt_zero.mpr r.lo)).congr ?_
  intro u; simp [Axis.tilt]

end Ray

end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
