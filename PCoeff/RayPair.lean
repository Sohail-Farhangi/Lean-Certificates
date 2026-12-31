module

public import PCoeff.RayTransport

/-! # Linear forms and density for a paired section -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Sector
open Radial MeasureTheory.Measure Module
open scoped Pointwise
variable {k : ℕ} (L : Space k →ₗ[ℝ] ℝ) {S U : Set (Space k)} {R B : ℝ}

variable {L} {M : Space k →ₗ[ℝ] ℝ} {X Y V : Set (Space k)}
  {m : ℝ} {T N H : Space k →ₗ[ℝ] Space k}


open scoped Matrix

def pairing (H : Space k →ₗ[ℝ] Space k) (x y : Space k) := H y ⬝ᵥ x

def weight (H : Space k →ₗ[ℝ] Space k) (x y : Space k) :=
  ((pairing H x y)^k)⁻¹

def west (H : Space k →ₗ[ℝ] Space k) (y : Space k) : Space k →ₗ[ℝ] ℝ where
  toFun x := H y ⬝ᵥ x
  map_add' _ _ := dotProduct_add _ _ _
  map_smul' _ _ := dotProduct_smul _ _ _

def east (H : Space k →ₗ[ℝ] Space k) (x : Space k) : Space k →ₗ[ℝ] ℝ where
  toFun y := H y ⬝ᵥ x
  map_add' y z := by rw [map_add,add_dotProduct]
  map_smul' r y := by rw [map_smul,smul_dotProduct,RingHom.id_apply]

theorem pairing_cont : Continuous (Function.uncurry (pairing H)) := by
  have hh := H.continuous_of_finiteDimensional
  unfold pairing Function.uncurry
  change Continuous fun z : Space k × Space k ↦ ∑ i, H z.2 i * z.1 i
  fun_prop

end Sector
end PMix.Fixed
