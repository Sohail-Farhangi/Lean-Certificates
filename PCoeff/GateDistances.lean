module

public import PCoeff.GateParts
public import PCoeff.GateDominates

/-! # Avoiding every nontrivial endpoint comparison simultaneously -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q : Rows (Fin k)} {i j o w : Fin k}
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


namespace Ray
variable (r : Ray K η)
include r


theorem distances (P : Plan k) (f : (Fin k → ℝ) →ₗ[ℝ] ℝ)
    (hf : ∃ y, f y ≠ 0) :
    ∀ᵐ x ∂volume, ∀ b : ℝ → ℝ, Tendsto (fun u ↦ b u/u) (𝓝[>] 0) (𝓝 0) →
      ∀ᶠ u in 𝓝[>] (0:ℝ), b u < |f (P.expand (Axis.width η u) (Axis.tilt K η u) x)| := by
  filter_upwards [vanish (f.comp (strong P)),vanish (f.comp (medium P)),
    vanish (f.comp (weak P K))] with x h₁ h₂ h₃ b hb
  obtain ⟨y,hy⟩ := hf
  have hn : f (strong P x) ≠ 0 ∨ f (medium P x) ≠ 0 ∨ f (weak P K x) ≠ 0 := by
    by_contra! ha
    have hu : f (strong P y) = 0 := h₁ ha.1 y
    have hv : f (medium P y) = 0 := h₂ ha.2.1 y
    have hw : f (weak P K y) = 0 := h₃ ha.2.2 y
    apply hy
    rw [← compose r.pos P y,map_add,map_add,map_smul,map_smul,hu,hv,hw,
      smul_zero,smul_zero,add_zero,add_zero]
  filter_upwards [unit_small,r.dominates hb hn] with u hu ht
  rw [expand_eq hu.1,map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  exact ht

end Ray

end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
