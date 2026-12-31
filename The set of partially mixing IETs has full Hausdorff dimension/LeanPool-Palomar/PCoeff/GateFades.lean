module

public import PCoeff.GateAverage
public import PCoeff.GateNoise

/-! # Negligible families over logarithmic slices -/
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



structure Fades (F : ℝ → Set (Joint k)) : Prop where
  finite : ∀ u ∈ Ioo (0:ℝ) 1, volume (F u) ≠ ∞
  tends : Tendsto (fun u ↦ volume.real (F u) / scale k u) (𝓝[>] 0) (𝓝 0)

theorem core (hc : P.Envelope p K F) (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) :
    volume (F u) ≠ ∞ := by
  have ha : F u ⊆ ⋃ m ∈ Finset.range (steps u + 1), diced P.main F (point u m) u := by
    intro y hy
    have hv := (hc.wide u hu.1 y hy).1
    obtain ⟨m,hn,hm⟩ := point_first hu hv.1 hv.2
    exact mem_iUnion₂.mpr ⟨m,hn,hy,hm⟩
  apply ne_top_of_le_ne_top _ ((measure_mono ha).trans (measure_biUnion_finset_le _ _))
  exact ENNReal.sum_ne_top.mpr fun m _ ↦ hc.finite (mul_pos hu.1 (by positivity)) hu.1

theorem fades_noisy (hK : 1 ≤ K) (hQ : 0 < Q)
    (hc : P.Envelope q K F) (hn : ∀ u, 0 < u → ∀ y ∈ F u, Noisy p Q u y) :
    Fades F :=
  ⟨core hc,average_zero hc (fun _ hη _ ↦ noisy_zero hK hQ hη hc hn)⟩

theorem fades_empty (hc : P.Envelope q K F)
    (hn : ∀ η ∈ Ico (0:ℝ) 1, Axis.Clear η →
      ∀ᵐ y ∂volume, ∀ᶠ u in 𝓝[>] (0:ℝ), y ∉ P.pull F K (Axis.width η u) u) :
    Fades F := by
  refine ⟨core hc,average_zero hc ?_⟩
  intro η hη he
  have hh := Plume.limit P hc.valid hc.openSet (fun u ↦ P.pull F K (Axis.width η u) u)
    ∅ (fun u ↦ hc.measurable _ _) (unit_small.mono fun _ hu ↦
      hc.applies (Axis.width_pos η hu.1) hu.1)
    ((hn η hη he).mono fun _ h ↦ h.mono fun _ hy ↦ iff_of_false hy (notMem_empty _))
  simpa [Plume.content,Plume.chunk,areaOf] using hh

end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
