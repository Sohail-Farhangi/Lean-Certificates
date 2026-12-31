module

public import PCoeff.MeshArea

/-! # Nullity of affine walls and the reversed Fubini criterion -/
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


theorem avoid (f : (Fin k → ℝ) →ₗ[ℝ] ℝ) (z : Fin k → ℝ) (hz : f z ≠ 0) (c : ℝ) :
    ∀ᵐ y ∂volume, f y ≠ c := by
  have hn : LinearMap.ker f ≠ ⊤ := by
    intro he
    apply hz
    exact LinearMap.mem_ker.mp (by rw [he]; exact Submodule.mem_top)
  apply ae_iff.mpr
  by_cases h : ∃ x, f x = c
  · obtain ⟨x,rfl⟩ := h
    let E := (LinearMap.ker f : Set (Fin k → ℝ))
    have hh : volume ((· + -x) ⁻¹' E) = 0 :=
      (measure_preimage_add_right volume (-x) E).trans (Measure.addHaar_submodule volume _ hn)
    refine measure_mono_null ?_ hh
    intro y hy
    change ¬f y ≠ f x at hy
    change f (y + -x) = 0
    rw [map_add,map_neg,not_not.mp hy,add_neg_cancel]
  exact (ae_iff.mp (Eventually.of_forall fun y hy ↦ h ⟨y,hy⟩))

theorem avoid_pair (P : (Fin k → ℝ) → (Fin k → ℝ) → Prop)
    (hm : MeasurableSet {a : (Fin k → ℝ) × (Fin k → ℝ) | P a.1 a.2})
    (h : ∀ᵐ z ∂volume, ∀ᵐ x ∂volume, P x z) :
    ∀ᵐ a : (Fin k → ℝ) × (Fin k → ℝ) ∂volume, P a.1 a.2 := by
  rw [Measure.volume_eq_prod,Measure.ae_prod_iff_ae_ae hm]
  exact (Measure.ae_ae_comm (p:=P) hm).mpr h

theorem generic_z (i : Fin k) :
    ∀ᵐ z : Fin k → ℝ ∂volume, z i ≠ 0 :=
  avoid (LinearMap.proj i) 1 (show (1:ℝ) ≠ 0 from one_ne_zero) 0

end Strand

end Hinge

end Prism
end PMix.Fixed
