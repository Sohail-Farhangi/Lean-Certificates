module

public import PCoeff.GateFades

/-! # Vanishing is stable under finite covers -/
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



variable {F₁ F₂ : ℝ → Set (Joint k)}

theorem Fades.cover (h₁ : Fades F₁) (h₂ : Fades F₂)
    (h : ∀ u, 0 < u → F u ⊆ F₁ u ∪ F₂ u) : Fades F := by
  have hf u (hu : u ∈ Ioo (0:ℝ) 1) :=
    ENNReal.add_ne_top.mpr ⟨h₁.finite u hu,h₂.finite u hu⟩
  have hh u (hu : u ∈ Ioo (0:ℝ) 1) :=
    (measure_mono (μ:=volume) (h u hu.1)).trans (measure_union_le _ _)
  refine ⟨fun u hu ↦ ne_top_of_le_ne_top (hf u hu) (hh u hu),?_⟩
  have ht := h₁.tends.add h₂.tends
  rw [zero_add] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (unit_small.mono fun _ hu ↦ div_nonneg measureReal_nonneg (scale_pos k hu).le) ?_
  filter_upwards [unit_small] with u hu
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (scale_pos k hu).le
  have he := ENNReal.toReal_mono (hf u hu) (hh u hu)
  rw [ENNReal.toReal_add (h₁.finite u hu) (h₂.finite u hu)] at he
  exact he

end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
