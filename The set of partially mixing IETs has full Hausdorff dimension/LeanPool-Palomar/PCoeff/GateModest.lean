module

public import PCoeff.GateSame
public import PCoeff.GateEvent

/-! # Truncation of visits by the return roof -/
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




def modest (D : Port p E J h.chart.val) (δ Q u : ℝ) :=
  {y ∈ D.event (h.lower δ Q u) | (y.1 ∈ slice J ∧ y.2 ∈ inlet p E) ∧
    roof 1 D.block ≤ Q * Hinge.size u}

theorem modest_meas (K : Return.Cut p E J) (hs : Standard p)
    (D : Port p E J h.chart.val) (δ Q u : ℝ) :
    MeasurableSet (h.modest D δ Q u) := by
  exact (D.event_meas K (h.event_lower ..)).inter
    (((breadth_patch K).meas.prod (inlet_patch K hs).meas).inter (MeasurableSet.const _))

theorem agree (g : Site p) (D : Port p E J h.chart.val) (P : Port p E J g.chart.val)
    (K : Return.Cut p E J) (hs : Standard p) (hk : 3 ≤ k) (hu : u ∈ Ioo (0:ℝ) 1)
    (ha : (x,z) ∈ h.modest D δ Q u) (hb : (x,z) ∈ g.modest P δ Q u) :
    D.start = P.start ∧ h = g ∧ D.block = P.block := by
  have he : D.block = P.block := by
    by_contra hn
    exact Set.disjoint_left.mp (K.disjoint 1 hn)
      ((D.tile_eq ha.2.1.1).mp ha.1.1) ((P.tile_eq hb.2.1.1).mp hb.1.1)
  have : NeZero k := K.ne
  have ht : Speed.length (spell P.block) ≤ Hazard.rangeAt Q u := by
    have hh := hb.2.2
    rw [roof_poslen _ (by decide)] at hh
    exact (Real.log_le_iff_le_exp (Speed.length_pos _)).mp hh
  suffices hc : D.start = P.start ∧ h = g from ⟨hc.1,hc.2,he⟩
  rcases le_total D.start.length P.start.length with hm|hm
  · exact h.same_time g D P K hs hk hu ha.2.1.2 ha.1 hb.1 he hm ht
  rw [← he] at ht
  obtain ⟨he',hh⟩ := g.same_time h P D K hs hk hu ha.2.1.2 hb.1 ha.1 he.symm hm ht
  exact ⟨he'.symm,hh.symm⟩


end Site

end Gate


end Strand

end Hinge

end Prism
end PMix.Fixed
