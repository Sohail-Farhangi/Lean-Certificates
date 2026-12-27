module
public import Revision.UMPeriod

/-! Centered vector-valued displacements on a compact abelian matrix group. -/
@[expose] public section
noncomputable section
namespace Katznelson.Expressions
open Finset
open Set Filter Topology Function NilBohr NilBohr.Alweiss Witness


namespace Curves
open NormedSpace

variable {E : Type} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]
namespace MatrixSet
variable (B : MatrixSet E) [FiniteDimensional ℝ E] [ProperSpace E]

theorem limit (hb : B.Abelian) (hr : B.Return) (v : ℤ → E)
    (hv : ∀ t, v t ∈ B.tangent) (h : ∀ φ : E →ₗ[ℝ] ℝ, Centered (fun t => φ (v t))) :
    Tendsto (fun n => exp (v n)) around (𝓝 1) := by
  let +nondep : NormedAlgebra ℚ E := NormedAlgebra.restrictScalars ℚ ℝ E
  let J := Fin (Module.finrank ℝ B.tangent)
  let e := Module.finBasis ℝ B.tangent
  obtain ⟨W,hw⟩ := B.tangent.exists_isCompl
  let d := B.tangent.projectionOnto W hw
  let f (j : J) : E →ₗ[ℝ] ℝ :=
    (LinearMap.proj j).comp (e.equivFun.toLinearMap.comp d)
  let w (j : J) (n : ℤ) := f j (v n) • (e j).val
  have hi (S : Finset J) (n : ℤ) : ∑ j ∈ S, w j n ∈ B.tangent :=
    B.tangent.sum_mem fun j _ => B.tangent.smul_mem _ (e j).property
  have ht (S : Finset J) :
      Tendsto (fun n => exp (∑ j ∈ S, w j n)) around (𝓝 1) := by
    induction S using Finset.induction_on with
    | empty => simpa using (tendsto_const_nhds (x:=(1:E)) (f:=around))
    | insert j S hj ih =>
      have he := (B.all_limit hb hr (e j).property (h (f j))).mul ih
      rw [one_mul] at he
      apply he.congr'
      filter_upwards with n
      rw [Finset.sum_insert hj,exp_add_of_commute
        (B.comm hb (B.tangent.smul_mem _ (e j).property) (hi S n))]
  apply (ht Finset.univ).congr'
  filter_upwards with n
  have hx := congrArg B.tangent.subtype (e.sum_equivFun (d (v n)))
  simp only [map_sum,map_smul] at hx
  congr 1
  exact hx.trans (congrArg B.tangent.subtype
    (Submodule.projectionOnto_apply_of_mem_left hw (hv n)))

end MatrixSet

end Curves

end Katznelson.Expressions
end
