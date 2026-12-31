module

public import PCoeff.GateCrop

/-! # A simultaneous cover for all chart and endpoint alarms -/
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



abbrev Tags (p : Rows (Fin k)) := Charts p × Bool × Fin k × Fin k

def flag (τ : Tags p) :=
  diff τ.1.val (if τ.2.1 then .top else .bottom) τ.2.2.1 τ.2.2.2

theorem not_calm (h : ¬Calm p D δ x) :
    ∃ τ : Tags p, x ∈ Hazard.Span.alarm (flag τ) p D δ := by
  unfold Calm at h
  push Not at h
  obtain ⟨q,σ,i,j,h⟩ := h
  cases σ
  · exact ⟨(q,true,i,j),h⟩
  exact ⟨(q,false,i,j),h⟩

def canopy (p : Rows (Fin k)) (P : Plan k) (R K Q η u : ℝ) :=
  ⋃ τ : Tags p, Hazard.Span.cropCap p P (flag τ) (Axis.width η u) (Axis.tilt K η u)
      (Hazard.rangeAt Q u) (Hazard.thin u) R

theorem canopy_zero (p : Rows (Fin k)) (P : Plan k)
    (hR : 0 < R) (hK : 1 ≤ K) (hQ : 0 < Q) (hη : η ∈ Ico (0:ℝ) 1) :
    Tendsto (fun u ↦ volume (canopy p P R K Q η u)) (𝓝[>] 0) (𝓝 0) := by
  let _ := Fintype.ofFinite (Tags p)
  have hh := tendsto_finsetSum (Finset.univ : Finset (Tags p))
    (fun τ _ ↦ crop_vanish p P (flag τ) hR hK hQ hη)
  rw [Finset.sum_const_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun _ ↦ bot_le) (Eventually.of_forall fun u ↦ ?_)
  exact (measure_iUnion_le _).trans_eq (tsum_fintype _)

end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
