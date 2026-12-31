module

public import PCoeff.AxisMono

/-! # Collecting all equal powers before testing the leading sign -/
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

theorem Poly.collect (h : Poly K η f) :
    ∃ (S : Finset (ℕ × ℕ)) (d : ℕ × ℕ → ℝ), (∀ l ∈ S, d l ≠ 0) ∧
      ∀ᶠ u in 𝓝[>] (0:ℝ), f u = ∑ l ∈ S, d l * mono K η l u := by
  obtain ⟨ι,F,e,c,hc⟩ := h
  let A := Finset.univ.image e
  let d (l) := ∑ i with e i = l, c i
  refine ⟨A.filter (fun l ↦ d l ≠ 0),d,fun _ hl ↦ (Finset.mem_filter.mp hl).2,?_⟩
  filter_upwards [hc] with u hu
  rw [hu]
  have hm (i : ι) (hi : i ∈ Finset.univ) : e i ∈ A := Finset.mem_image_of_mem e hi
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  symm
  refine (Finset.sum_subset (Finset.filter_subset _ A) ?_).trans ?_
  · intro l hl h'
    have hd : d l = 0 := by
      by_contra hn
      exact h' (Finset.mem_filter.mpr ⟨hl,hn⟩)
    rw [hd,zero_mul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  unfold d
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [(Finset.mem_filter.mp hi).2]

end Axis

end Strand

end Hinge

end Prism
end PMix.Fixed
