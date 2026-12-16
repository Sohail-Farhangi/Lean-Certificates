module

public import NilBohr.ComponentsLocalChart
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # A bounded splitting of continuous cocycles on compact groups -/

@[expose] public section
noncomputable section
namespace NilBohr.HKM

open Function Set Topology Filter MeasureTheory TopologicalSpace

theorem compact_split {B E : Type} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [T2Space B] [CompactSpace B] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (c : B → B → E) (hc : Continuous (uncurry c))
    (he : ∀ x y z, c x y + c (x*y) z = c x (y*z) + c y z)
    (r : ℝ) (hr : ∀ x y, ‖c x y‖ ≤ r) :
    ∃ b : B → E, Continuous b ∧ (∀ x, ‖b x‖ ≤ r) ∧
      ∀ x y, c x y + b (x*y) = b x + b y := by
  let := borel B
  let : BorelSpace B := ⟨rfl⟩
  let K : PositiveCompacts B := ⟨⟨univ,isCompact_univ⟩,by simp⟩
  let μ := Measure.haarMeasure K
  let : IsProbabilityMeasure μ := isProbabilityMeasure_iff.mpr (Measure.haarMeasure_self (K₀ := K))
  let F : C(B × B,E) := ⟨fun p => c p.2 p.1,hc.comp continuous_swap⟩
  have hi : Integrable F.curry μ :=
    F.curry.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h (x : B) : Integrable (c x) μ :=
    (show Continuous (c x) from hc.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let b := fun x => ∫ y, c x y ∂μ
  refine ⟨b,?_,fun x => ?_,fun x y => ?_⟩
  · exact (∫ y, F.curry y ∂μ).continuous.congr (fun x => ContinuousMap.integral_apply hi x)
  · simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const (μ := μ)
      (f := c x) (C := r) (ae_of_all _ (hr x))
  · have hxy : Integrable (fun z => c x (y*z)) μ :=
      (show Continuous (fun z => c x (y*z)) from hc.comp
        (continuous_const.prodMk (continuous_const.mul continuous_id))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    have hh := congrArg (fun f : B → E => ∫ z, f z ∂μ) (funext (he x y))
    simpa only [integral_add (integrable_const _) (h _),integral_add hxy (h _),integral_const,
      probReal_univ,one_smul,integral_mul_left_eq_self,b] using hh

end NilBohr.HKM
