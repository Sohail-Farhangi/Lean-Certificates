module

public import PCoeff.RayOrient

/-! # Chart windows and volume on the facing coordinate system -/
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

open Dock Return PMix.Marker
variable {δ : ℝ} {Y₀ : ℝ → Set (Joint k)}

open Shape
variable {β : Bool} {Q : ℝ}


open Sector

theorem rotated_region (β : Bool) (p : Rows (Fin k)) (w : Fin k)
    {F : Set (Joint k)} (hf : Dock.Event F) :
    volume (region p (reorient β ⁻¹' F) (readWidth w)) =
      volume (region (face β p) F (readWidth w)) := by
  have hm : MeasurableSet (region (face β p) F (readWidth w)) :=
    (adm_open _).measurableSet.inter ((event_unit _ hf).meas.inter
      (measurableSet_Ioc.preimage (read_gauge (face β p) w F).meas))
  rw [← (oriented β).measure_preimage hm.nullMeasurableSet]
  congr 1
  ext y
  simp only [Dock.region,admissible,mem_inter_iff,Set.mem_ofPred_eq,Shell.strip,Dock.unit,
    Set.mem_preimage,reorient,face_pair,inside_oriented,readWidth]

namespace Anchor
variable (h : Anchor p)

def upper (u : ℝ) :=
  reorient h.side ⁻¹' flash (face h.side h.chart.val) h.i h.j h.w u

def lower (δ Q u : ℝ) :=
  reorient h.side ⁻¹' spark (face h.side h.chart.val) h.i h.j h.w δ Q u

theorem event_upper (u : ℝ) : Dock.Event (h.upper u) :=
  event_oriented _ (flash_event ..)

theorem event_lower (δ Q u : ℝ) : Dock.Event (h.lower δ Q u) :=
  event_oriented _ (spark_event ..)

theorem lower_sub (δ Q u : ℝ) : h.lower δ Q u ⊆ h.upper u := fun _ ha ↦ ha.1.1

end Anchor

end Strand

end Hinge

end Prism
end PMix.Fixed
