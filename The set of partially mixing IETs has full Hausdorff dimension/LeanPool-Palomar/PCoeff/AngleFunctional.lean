module

public import PCoeff.ScoreScene

/-! # Normalized future tests are distinct from the zero functional -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Mosaic
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Matrix Classical
open Return Radial Radial.Plant PMix.SectionMap PMix.Marker PMix.Fixed.Pencil
open Thread Thread.Wings Peak PMix.Lineage Tape
variable {p n m : ℕ} {π : Equiv.Perm (Fin (p+2))} {S : Shining π}
  {x y z v f τ : Space (p+2)} {s t u a c d D R M δ K L T : ℝ} {i j : Fin (p+2)}

open Incidence
namespace Bridge
variable (Z : Shaft S) (W : Wings S K L T n) {ε : ℝ}
  {X Y : Set (Space (p+2))} {μ ν : Measure (Space (p+2))}

open PMix.Wedge
variable {q : Box S} {v₀ w₀ : Row S.base.dim} {j e : ℕ}


def normalMap (S : Shining π) (q : Box S) :
    Row S.base.dim →L[ℝ] Space (p+2) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp
    (LinearMap.mk₂ ℝ (fun (v : Row S.base.dim) (y : Space (p+2)) ↦
      ((row S.row y ᵥ* S.base.inc) ᵥ* op S q) ⬝ᵥ v)
    (by intros; rw [dotProduct_add])
    (by intros; rw [dotProduct_smul])
    (by intros; rw [map_add,add_vecMul,add_vecMul,add_dotProduct])
    (by intros; rw [map_smul,smul_vecMul,smul_vecMul,smul_dotProduct])))

theorem normal_eval (v : Row S.base.dim) (y : Space (p+2)) :
    normalMap S q v y = entrance S q y ⬝ᵥ v := rfl

theorem normal_ne (hv : v₀ ≠ 0) (q : Box S) : normalMap S q v₀ ≠ 0 := by
  intro he
  have hh (y) : height S.row y ⬝ᵥ (S.base.inc *ᵥ (op S q *ᵥ v₀)) = 0 := by
    rw [dotProduct_mulVec,dotProduct_mulVec]
    change normalMap S q v₀ y = 0
    rw [he]; rfl
  have ha := S.base.pure _ (S.base.inc_in _) (height_zero S.standard.1 hh)
  have hz : op S q *ᵥ v₀ = 0 :=
    S.base.inc_inj (ha.trans (mulVec_zero _).symm)
  obtain ⟨_,h⟩ := all_growth S
  exact hv (mulVec_injective_iff_isUnit.mpr (h.adm q).unit (hz.trans (mulVec_zero _).symm))

end Bridge

end Mosaic

end PMix.Fixed
