module

public import NilBohr.ComponentsRootDefs
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Squaring in a Lie group chart

At the identity, multiplication in a chart has the identity map as
both partial derivatives. Its restriction to the diagonal therefore
has strict derivative twice the identity.
-/

@[expose] public section
noncomputable section

namespace NilBohr.NilSystems.Components

open Filter Set Function
open scoped Topology Manifold ContDiff NNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def twice (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : E ≃L[ℝ] E :=
  ContinuousLinearEquiv.smulLeft (Units.mk0 (2 : ℝ) two_ne_zero)

theorem twice_apply (x : E) : twice E x = x + x := by
  change (2 : ℝ) • x = _
  rw [two_smul]

theorem half_apply (x : E) : (twice E).symm x = (2 : ℝ)⁻¹ • x := rfl

theorem strict_diagonal {f : E × E → E} {a : E}
    (hf : ContDiffAt ℝ ∞ f (a,a))
    (hl : ∀ᶠ x in 𝓝 a, f (x,a) = x) (hr : ∀ᶠ x in 𝓝 a, f (a,x) = x) :
    HasStrictFDerivAt (fun x => f (x,x)) (twice E : E →L[ℝ] E) a := by
  let L := fderiv ℝ f (a,a)
  have hd : HasStrictFDerivAt f L (a,a) := hf.hasStrictFDerivAt (by simp)
  have hi := hasStrictFDerivAt_id (𝕜 := ℝ) a
  have hc := hasStrictFDerivAt_const (𝕜 := ℝ) a a
  have he (x : E) : L (x,0) = x := by
    have hder := (hd.comp (f := fun x => (x,a)) a (hi.prodMk hc)).hasFDerivAt
    have hid := hi.hasFDerivAt.congr_of_eventuallyEq
      (show (fun x => f (x,a)) =ᶠ[𝓝 a] id from hl)
    exact DFunLike.congr_fun (hder.unique hid) x
  have he' (x : E) : L (0,x) = x := by
    have hder := (hd.comp a (hc.prodMk hi)).hasFDerivAt
    have hid := hi.hasFDerivAt.congr_of_eventuallyEq
      (show (fun x => f (a,x)) =ᶠ[𝓝 a] id from hr)
    exact DFunLike.congr_fun (hder.unique hid) x
  apply (hd.comp (f := fun x => (x,x)) a (hi.prodMk hi)).congr_fderiv
  ext x
  change L (x,x) = twice E x
  rw [show ((x,x) : E × E) = (x,0) + (0,x) by simp,map_add,he,he',twice_apply]

variable {G : Type} [Group G] [TopologicalSpace G] [ChartedSpace E G]
  [LieGroup 𝓘(ℝ, E) ∞ G]

theorem chart_multiplication :
    ContDiffAt ℝ ∞
      (fun p : E × E => (chartAt E (1 : G))
        ((chartAt E (1 : G)).symm p.1 * (chartAt E (1 : G)).symm p.2))
      ((chartAt E (1 : G)) 1,(chartAt E (1 : G)) 1) := by
  have he := (contMDiffAt_iff.mp
    (contMDiff_mul 𝓘(ℝ, E) ∞ ((1,1) : G × G))).2
  dsimp only at he
  rw [mul_one,ModelWithCorners.Boundaryless.range_eq_univ,contDiffWithinAt_univ,
    extChartAt_prod] at he
  exact he

theorem chart_squaring :
    HasStrictFDerivAt
      (fun y : E => (chartAt E (1 : G))
        ((chartAt E (1 : G)).symm y * (chartAt E (1 : G)).symm y))
      (twice E : E →L[ℝ] E) ((chartAt E (1 : G)) 1) := by
  let e := chartAt E (1 : G)
  have hm : (1 : G) ∈ e.source := mem_chart_source _ _
  have ht : e.target ∈ 𝓝 (e 1) := e.open_target.mem_nhds (e.map_source hm)
  apply strict_diagonal (chart_multiplication (G := G) (E := E))
  · filter_upwards [ht] with x hx
    change e (e.symm x * e.symm (e 1)) = x
    rw [e.left_inv hm,mul_one,e.right_inv hx]
  · filter_upwards [ht] with x hx
    change e (e.symm (e 1) * e.symm x) = x
    rw [e.left_inv hm,one_mul,e.right_inv hx]

end NilBohr.NilSystems.Components
