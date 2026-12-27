module
public import Revision.ALemma
public import Revision.APModel

/-! The projection and window lemmas for complex-valued inputs via realification. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
namespace Plane
variable (P : Plane)
abbrev HC := Lp ℂ 2 P.μ

def CU (a : Pair) : P.HC →ₗᵢ[ℝ] P.HC := Lp.compMeasurePreservingₗᵢ ℝ _ (P.mp a)

def CP : Powers P.HC where
  A n := P.CU (b n)
  zero x := by
    have he : P.S (b 0) = id := funext P.zero
    change Lp.compMeasurePreserving _ (P.mp _) x = _
    simpa only [he] using! Lp.compMeasurePreserving_id_apply x
  add i j x := by
    have he : P.S (b (i+j)) = P.S (b j) ∘ P.S (b i) := funext fun y => by
      rw [add_comm,b_add,P.add]; rfl
    change Lp.compMeasurePreserving _ (P.mp _) x = _
    simpa only [he] using! Lp.compMeasurePreserving_comp_apply x (P.mp (b j)) (P.mp (b i))

theorem part_eq (L : ℂ →L[ℝ] ℝ) (x : P.HC) (v : Pair) :
    P.U v (L.compLpL 2 P.μ x) = L.compLpL 2 P.μ (P.CU v x) := by
  apply Lp.ext
  refine (P.u_ae _ _).trans (EventuallyEq.trans ?_ (L.coeFn_compLpL _).symm)
  filter_upwards [(P.mp v).quasiMeasurePreserving.ae (L.coeFn_compLpL x),
    Lp.coeFn_compMeasurePreserving x (P.mp v)] with z hz ha
  exact hz.trans (congrArg L ha.symm)

theorem real_iff {x y : P.HC} (h : ∀ L : ℂ →L[ℝ] ℝ, L.compLpL 2 P.μ x = L.compLpL 2 P.μ y) :
    x = y := by
  have hh (L : ℂ →L[ℝ] ℝ) : ∀ᵐ z ∂P.μ, L (x z) = L (y z) := by
    have ht := L.coeFn_compLpL x
    rw [h] at ht
    exact ht.symm.trans (L.coeFn_compLpL y)
  apply Lp.ext
  filter_upwards [hh Complex.reCLM,hh Complex.imCLM] with z h1 h2
  exact Complex.ext h1 h2

theorem detects {V : Times} (h : Resolves V P) : P.CP.Detects V := by
  intro x hx
  apply (P.CP.mem x).mpr
  apply P.real_iff
  intro L
  change L.compLpL _ _ (P.CU (b 1) x) = _
  rw [← P.part_eq]
  apply h
  intro n hn
  simp only [P.part_eq]
  exact ((L.compLpL 2 P.μ).continuous.tendsto x).comp (hx n hn)

end Plane

end Katznelson.Lifting.Averaging
end
