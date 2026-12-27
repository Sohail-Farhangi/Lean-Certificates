module
public import Revision.UMCurve
public import Revision.ULSpace

/-! Differentiating the shift and constant-conjugation constraints. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace RegisterAction
open scoped Pointwise
namespace Stability
open Curves NormedSpace
variable {A : Register} {K E : Type} [Group K] [TopologicalSpace K] [NormedRing E]
    [NormedAlgebra ℝ E] [CompleteSpace E] [CompactSpace K] [IsTopologicalGroup K]
    (P : Pack A K) (ρ : Model K E)

theorem lie_shift {v : A.Row → E} (hv : v ∈ ρ.lie (L P) (closed_L P)) (a : A.Row) :
    ((fun r => v (r+a)) - v) ∈ ρ.lie P.H P.closed := by
  choose x hx he using ρ.section_exp (L P) (closed_L P) hv
  apply ρ.differentiates P.H P.closed (fun t => shift A a (x t) * (x t)⁻¹)
    (fun t => (hx t).2.2 a)
  · rw [ρ.initial he]; ext1; simp [shift]
  intro i
  have hn (t : ℝ) : ρ.rep (x t i)⁻¹ = exp (t • -v i) := by
    rw [smul_neg]; exact ρ.neg_curve (he _ _)
  simp only [Pi.mul_apply, Pi.inv_apply,shift,map_mul,he,hn,Pi.sub_apply,sub_eq_add_neg]
  simpa only [zero_smul,exp_zero,mul_one,one_mul] using!
    (MatrixSet.dexp (v (i+a))).mul (MatrixSet.dexp (-v i))

theorem lie_conj {v : A.Row → E} (hv : v ∈ ρ.lie (L P) (closed_L P)) (k : K) :
    ((fun r => ρ.rep k * v r * ρ.rep k⁻¹) - v) ∈ ρ.lie P.H P.closed := by
  choose x hx he using ρ.section_exp (L P) (closed_L P) hv
  let b : Array A K := fun _ => k
  apply ρ.differentiates P.H P.closed (fun t => b * (x t * b⁻¹ * (x t)⁻¹))
    (fun t => P.H.mul_mem (P.diag k) ((hx t).1 _ (P.diag k⁻¹)))
  · rw [ρ.initial he]; simp
  intro i
  have hn (t : ℝ) : ρ.rep (x t i)⁻¹ = exp (t • -v i) := by
    rw [smul_neg]; exact ρ.neg_curve (he _ _)
  simp only [Pi.mul_apply, Pi.inv_apply,b,map_mul,he,hn,Pi.sub_apply,sub_eq_add_neg]
  have hm := ((((MatrixSet.dexp (v i)).mul_const (ρ.rep k⁻¹)).mul
    (MatrixSet.dexp (-v i))).const_mul (ρ.rep k))
  simpa only [Pi.mul_apply,zero_smul,exp_zero,mul_one,one_mul,mul_add,← mul_assoc,
    ← map_mul,mul_inv_cancel,map_one] using! hm


end Stability

end RegisterAction

end Katznelson.Lifting
end
