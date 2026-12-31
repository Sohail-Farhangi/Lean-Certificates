module

public import PCoeff.MeshDiced

/-! # A squeeze test for families with the same limiting profile -/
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


structure Settle (p : Rows (Fin k)) (i j w : Fin k) (Y : ℝ → Set (Joint k)) : Prop where
  meas : ∀ u, MeasurableSet (Y u)
  span : ∀ u, 0 < u → ∀ y ∈ Y u, y.1 i ∈ Ioc u 1
  small : ∀ a u, 0 < a → 0 < u → diced i Y a u ⊆ crystal p i j w a u
  full : ∀ a u : ℕ → ℝ, Corner atTop a u → ∀ᵐ y ∂volume, ∀ᶠ t in atTop,
    y ∈ jewel p i j w → inflate i j w (a t) (u t) y ∈ Y (u t)

variable {Y₀ : ℝ → Set (Joint k)}

theorem Settle.same (h : Settle p i j w Y₀) (L : Fan p i j w)
    {a u : ℕ → ℝ} (hc : Corner atTop a u) : ∀ᵐ y ∂volume, ∀ᶠ t in atTop,
    y ∈ inflate i j w (a t) (u t) ⁻¹' diced i Y₀ (a t) (u t) ↔ y ∈ jewel p i j w := by
  filter_upwards [h.full a u hc,hc.settles L] with y hy h'
  filter_upwards [hy,h'] with t ht ht'
  exact ⟨fun hm ↦ ht'.mp (h.small _ _ (hc.pos t) (hc.small t) hm),
    fun hm ↦ ⟨ht hm,(ht'.mpr hm).1.scale⟩⟩

theorem Settle.meas_diced (h : Settle p i j w Y₀) (a u : ℝ) :
    MeasurableSet (diced i Y₀ a u) :=
  (h.meas u).inter (measurableSet_Ioc.preimage ((measurable_pi_apply i).comp measurable_fst))

end Strand

end Hinge

end Prism
end PMix.Fixed
