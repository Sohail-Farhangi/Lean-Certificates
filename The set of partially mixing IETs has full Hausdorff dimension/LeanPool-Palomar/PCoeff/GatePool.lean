module

public import PCoeff.GateModest

/-! # Exact counts and disjointness on the truncated return blocks -/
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

namespace Site
variable (h : Site p)

variable {D : Port p E J h.chart.val}




def pool (E J : List (Arrow (Fin k))) (δ Q u : ℝ) :=
  ⋃ D : Port p E J h.chart.val, h.modest D δ Q u

theorem pool_meas (K : Return.Cut p E J) (hs : Standard p) (δ Q u : ℝ) :
    MeasurableSet (h.pool E J δ Q u) := MeasurableSet.iUnion fun D ↦ h.modest_meas K hs D _ _ _

theorem pool_exact (K : Return.Cut p E J) (hs : Standard p) (hk : 3 ≤ k)
    (hu : u ∈ Ioo (0:ℝ) 1) (δ Q : ℝ) :
    pairedLaw p E J (h.pool E J δ Q u) =
      ∑' D : Port p E J h.chart.val, pairedLaw p E J (h.modest D δ Q u) := by
  apply measure_iUnion _ (fun D ↦ h.modest_meas K hs D _ _ _)
  intro P D hn
  apply Set.disjoint_left.mpr
  rintro ⟨x,z⟩ ha hb
  obtain ⟨he,_,hg⟩ := h.agree h P D K hs hk hu ha hb
  have ht : P.start ++ P.rest = D.start ++ D.rest := by rw [← P.form,← D.form,hg]
  rw [he] at ht
  exact hn (Port.ext he (List.append_cancel_left ht) (congrFun hg 0))

theorem pools_disjoint (K : Return.Cut p E J) (hs : Standard p) (hk : 3 ≤ k)
    (hu : u ∈ Ioo (0:ℝ) 1) (δ Q : ℝ) :
    Pairwise (fun h g : Site p ↦ Disjoint (h.pool E J δ Q u) (g.pool E J δ Q u)) := by
  intro h g hn
  apply Set.disjoint_left.mpr
  rintro ⟨x,z⟩ ha hb
  obtain ⟨D,ha⟩ := mem_iUnion.mp ha
  obtain ⟨P,hb⟩ := mem_iUnion.mp hb
  exact hn (h.agree g D P K hs hk hu ha hb).2.1


end Site

end Gate


end Strand

end Hinge

end Prism
end PMix.Fixed
