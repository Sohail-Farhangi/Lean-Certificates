module
public import Szemeredi.GraphTests
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

/-! # The conditional expectation operator of a joining -/
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

abbrev Hilb {X : Type*} [MeasurableSpace X] (μ : ProbabilityMeasure X) :=
  H (μ : Measure X)

def mark (μ : ProbabilityMeasure X) {A : Set X} (ha : MeasurableSet A) : Hilb μ :=
  indicatorConstLp 2 ha (measure_ne_top _ _) 1

structure Joining (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) where
  law : ProbabilityMeasure (X × Y)
  input : MeasurePreserving Prod.fst (law : Measure (X × Y)) (μ : Measure X)
  output : MeasurePreserving Prod.snd (law : Measure (X × Y)) (ν : Measure Y)

namespace Joining
variable {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y} (J : Joining μ ν)

def left : Hilb μ →ₗᵢ[ℝ] Hilb J.law := Lp.compMeasurePreservingₗᵢ ℝ _ J.input
def right : Hilb ν →ₗᵢ[ℝ] Hilb J.law := Lp.compMeasurePreservingₗᵢ ℝ _ J.output

def op : Hilb ν →L[ℝ] Hilb μ :=
  (ContinuousLinearMap.adjoint J.left.toContinuousLinearMap).comp J.right.toContinuousLinearMap

theorem pairing (f : Hilb μ) (g : Hilb ν) :
    ⟪f,J.op g⟫ = ⟪J.left f, J.right g⟫ := by
  exact ContinuousLinearMap.adjoint_inner_right J.left.toContinuousLinearMap f (J.right g)

theorem op_norm (g : Hilb ν) : ‖J.op g‖ ≤ ‖g‖ := by
  have h := real_inner_le_norm (J.left (J.op g)) (J.right g)
  rw [← J.pairing,real_inner_self_eq_norm_sq,LinearIsometry.norm_map,
    LinearIsometry.norm_map] at h
  nlinarith [norm_nonneg (J.op g),norm_nonneg g]

theorem rect {A : Set X} {B : Set Y} (ha : MeasurableSet A) (hb : MeasurableSet B) :
    ⟪mark μ ha,J.op (mark ν hb)⟫ = (J.law : Measure _).real (A ×ˢ B) := by
  rw [J.pairing]
  exact L2.real_inner_indicatorConstLp_one_indicatorConstLp_one
    (ha.preimage J.input.measurable) (hb.preimage J.output.measurable)

variable (D : Joining μ μ)

theorem fixed (f : Hilb μ) : D.op f = f ↔ D.left f = D.right f := by
  have he : ‖D.left f - D.right f‖^2 =
      ‖f‖^2 - 2*⟪f,D.op f⟫ + ‖f‖^2 := by
    rw [norm_sub_sq_real,D.pairing,LinearIsometry.norm_map,LinearIsometry.norm_map]
  constructor
  · intro h
    rw [h,real_inner_self_eq_norm_sq] at he
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    nlinarith
  · intro h
    apply ext_inner_left ℝ
    intro y
    rw [D.pairing,← h,LinearIsometry.inner_map_map]

theorem fixed_ae (f : Hilb μ) : D.op f = f ↔
    f ∘ Prod.fst =ᵐ[(D.law : Measure (X × X))] f ∘ Prod.snd := by
  rw [D.fixed]
  have hl : D.left f =ᵐ[(D.law : Measure _)] f ∘ Prod.fst :=
    Lp.coeFn_compMeasurePreserving f D.input
  have hr : D.right f =ᵐ[(D.law : Measure _)] f ∘ Prod.snd :=
    Lp.coeFn_compMeasurePreserving f D.output
  constructor
  · intro h
    rw [h] at hl
    exact hl.symm.trans hr
  · exact fun h => Lp.ext (hl.trans (h.trans hr.symm))

end Joining
end Szemeredi.Graph
