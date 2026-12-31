module

public import PCoeff.GulfDeep

/-! # Visits outside the certified pairwise-disjoint family -/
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
namespace Gulf
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}

open Helm Cliff
variable {K L : ℝ}

open Boom

open Pier
variable {D F₀' : ℝ}

open Riding.Wake
variable {A₀ J₀ : ℕ} {b₁ c₁ h₁ : ℝ}

open Cape Riding.Rill PMix.SectionMap Radial.Upper


def stray (h : Site p) (E J : List (Arrow (Fin k))) (δ Q u : ℝ) :=
  ⋃ D : Port p E J h.chart.val, D.event (h.zone u) \ h.modest D δ Q u

theorem stray_sum (h : Site p) (K : Cut p E J) (hs : Standard p) (hc : Clean (E++J))
    (hk : 3 ≤ k) (hu : u ∈ Ioo (0:ℝ) 1) (δ Q : ℝ) :
    normalizer p E J * (pairedLaw p E J (stray h E J δ Q u) +
      pairedLaw p E J (h.pool E J δ Q u)) ≤ h.cost u := by
  rw [Site.cost,Axis.strip,kac K hs hc h.chart.property (h.zone_event u) (read_gauge ..),
    h.pool_exact K hs hk hu]
  apply mul_le_mul_of_nonneg_left _ bot_le
  unfold stray
  refine (add_le_add (measure_iUnion_le _) le_rfl).trans_eq ?_
  rw [← ENNReal.tsum_add]
  apply tsum_congr
  intro D
  have hh : h.modest D δ Q u ⊆ D.event (h.zone u) :=
    fun _ ha ↦ ⟨ha.1.1,h.lower_sub _ _ _ ha.1.2⟩
  simpa only [inter_eq_self_of_subset_right hh] using
    measure_sdiff_add_inter (μ:=pairedLaw p E J) (D.event (h.zone u)) (h.modest_meas K hs D δ Q u)

end Gulf

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
