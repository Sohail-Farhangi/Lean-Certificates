module

public import PCoeff.StrandCover
public import PCoeff.Observed

/-! # Separating the remaining large-product comparisons -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed




variable {k : ℕ} {u v : ℝ} {g : Bool} {π : Equiv.Perm (Fin k)}
namespace Peak.Channeled
open PMix.Rauzy Return Defect Suspend Fabric
open scoped Matrix
variable {C : Channeled π} {x z : Fin k → ℝ} {s t : ℝ}

namespace Spot
variable {X Y : Spot C} {H : Block C.row C.L C.R 1}


open PMix.SectionMap

variable {f : Fin k → ℝ}

open PMix.Fixed.Clock Edge Traverse Traverse.Bank


open Prism.Hinge Prism.Hinge.Strand


open Radial
variable {a δ : ℝ}

def burst (C : Channeled π) (u a : ℝ) :=
  {y : Space k × Space k | y.2 ∈ inlet C.row C.L ∧
    ∃ H : Block C.row C.L C.R 1, ∃ x ∈ slice C.R, widthMap H x = y.1 ∧
    ∃ f, Wins H u x y.2 f ∧ a ≤ |C.row.jump y.1 ⬝ᵥ f| * (height C.row y.2 ⬝ᵥ f)}

theorem apart (hc : Prism.Solitary C.row) (hu : Gently C u) (hd : δ ∈ Ioc (0:ℝ) 1)
    (hb : ∀ s t : ℝ, |s| *t < a → bill C s t u < δ * (Speed.length C.L)⁻¹) :
    observed (test C.row C.L C.R) u ⊆ Strand.cover C.row C.L C.R u δ ∪ burst C u a := by
  rintro ⟨y,z⟩ ⟨hz,H,x,hx,hy,hh⟩
  change widthMap H x = y at hy
  subst y
  obtain ⟨f,hf⟩ := mem_test.mp hh
  let s := C.row.jump (widthMap H x) ⬝ᵥ f
  let t := height C.row z ⬝ᵥ f
  rcases le_or_gt a (|s| *t) with h|h
  · exact Or.inr ⟨hz,H,x,hx,rfl,f,hf,h⟩
  have he := (area_normal C.cut C.standard (width_apply C.cut H hx).1 (inlet_source hz)).1
  rw [dotProduct_comm] at he
  obtain ⟨q,w,D,_,hh⟩ := target_visit hc hx (inlet_source hz) hu hf rfl rfl hd.2
    ((hb s t h).trans_le (mul_le_mul_of_nonneg_left he hd.1.le))
  exact Or.inl (mem_iUnion.mpr ⟨⟨q,_,D.left⟩,mem_iUnion.mpr ⟨w,mem_iUnion.mpr ⟨D,hh⟩⟩⟩)

end Spot
end Peak.Channeled

end PMix.Fixed
