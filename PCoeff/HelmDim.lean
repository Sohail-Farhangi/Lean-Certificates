module

public import PCoeff.GateFull
public import PCoeff.HelmRun

/-! # The homogeneous part of the terminal section outside the regular window -/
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

open Defect Peak PMix.Window
variable {π : Equiv.Perm (Fin k)} {T : Shining π} {g : ℝ}


open Peak.Channeled.Spot Peak.Channeled

variable {H : Block T.row T.L T.R 1} {f b' : Fin k → ℝ}

open Riding.Sea RankBand Traverse
variable {τ : ℝ}

variable {δ' R' : ℝ}

open Basin.Moor
variable {W : List (Fin k)}


namespace Bay
variable {D₁ : List (Fin k)}

open Harbor Flint
namespace Helm
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}


variable (h : Site p)

def dimmer (δ u : ℝ) := h.zone u \ h.lower δ 1 u

theorem dim_event (δ u : ℝ) : Dock.Event (dimmer h δ u) := by
  refine ⟨(h.zone_event _).meas.diff (h.event_lower ..).meas,?_⟩
  intro x z a b ha hb
  simp only [dimmer,Set.mem_sdiff,(h.zone_event u).scale a b ha hb,
    (h.event_lower δ 1 u).scale a b ha hb]

def billow (δ u : ℝ) :=
  Dock.region h.chart.val (dimmer h δ u) (readWidth h.w)

theorem billow_eq (δ u : ℝ) :
    billow h δ u = Axis.strip h.chart.val h.w h.zone u \
      Dock.region h.chart.val (h.lower δ 1 u) (readWidth h.w) := by
  ext a
  change (_ ∧ ((_ ∧ ¬ _) ∧ _) ∧ _) ↔ (_ ∧ (_ ∧ _) ∧ _) ∧ ¬ (_ ∧ (_ ∧ _) ∧ _)
  tauto

theorem billow_le (δ u : ℝ) : billow h δ u ⊆ Axis.strip h.chart.val h.w h.zone u := by
  rw [billow_eq]
  exact sdiff_subset

end Helm

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
