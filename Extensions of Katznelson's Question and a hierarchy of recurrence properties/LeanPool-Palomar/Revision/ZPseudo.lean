module
public import Revision.ZRank
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.LinearAlgebra.Lagrange

/-! Polynomial pseudo-inverse square root on the finite space of solutions. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.ZeroMean
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
open Matrix
open Polynomial

theorem pseudo {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L : Module.End ℝ E) (hs : L.IsSymmetric)
    (hp : ∀ x, 0 ≤ ⟪L x,x⟫) :
    ∃ p : ℝ[X], ∀ x, L (aeval L p (L (aeval L p x))) = L x := by
  classical
  let b := hs.eigenvectorBasis rfl
  let e := hs.eigenvalues rfl
  let r : ℝ → ℝ := fun t => (Real.sqrt t)⁻¹
  let p := Lagrange.interpolate (Finset.univ.image e) id r
  have he (i) : L (b i) = e i • b i := hs.apply_eigenvectorBasis rfl i
  have hv (i) : aeval L p (b i) = r (e i) • b i := by
    rw [Module.End.aeval_apply_of_mem_apply_eq_smul (he i)]
    have hx : e i ∈ Finset.univ.image e := Finset.mem_image_of_mem _ (Finset.mem_univ i)
    rw [show eval (e i) p = r (e i) from
      Lagrange.eval_interpolate_at_node (v:=id) r (injOn_id _) hx]
  suffices L * aeval L p * L * aeval L p = L from
    ⟨p, fun x => DFunLike.congr_fun this x⟩
  apply b.toBasis.ext
  intro i
  change (L * aeval L p * L * aeval L p) (b i) = L (b i)
  have hnn : 0 ≤ e i := by
    have hi := hp (b i)
    rwa [he,real_inner_smul_left,b.inner_eq_one i,mul_one] at hi
  simp only [Module.End.mul_apply,map_smul,hv,he,smul_smul]
  congr 1
  rcases hnn.eq_or_lt with h|h
  · simp [← h]
  have hr := Real.sq_sqrt h.le
  have ht := Real.sqrt_pos.2 h
  unfold r
  field_simp
  nlinarith

end Katznelson.Lifting.Averaging.ZeroMean
end
