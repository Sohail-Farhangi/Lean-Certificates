module

public import PCoeff.FabricEngine
public import PMix.TwistMixture

/-! # Integrating the absence of off-diagonal fixed vectors -/
@[expose] public section
noncomputable section

section
namespace PMix.Fixed.Fabric.Sheet
open PMix.Sectors PMix.Rauzy
open Set MeasureTheory Filter
open scoped Topology
variable {n : ℕ} (C : Sheet (n+1)) {ν : Measure C.Pair}

open PMix.Twist PMix.Variation PMix.Zip Period
open scoped Classical Matrix
variable {z w : Book (n+1)} {p : C.Points} {s t : ℝ}

open PMix.Components

open ProbabilityTheory
open scoped ProbabilityTheory
variable {π : Measure (Book (n+1))}


theorem alone_diag [IsFiniteMeasure ν] (h : ∀ᵐ p ∂ν, p.1 = p.2) : C.Alone ν π := by
  intro f _ _
  have : MeasurableEq C.Points := by have := C.std; infer_instance
  have ha : ∀ᵐ p ∂π.prod ν, p.2.1 = p.2.2 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_snd.fst measurable_snd.snd)).mpr
      (.of_forall fun _ ↦ h)
  filter_upwards [ha] with p hp hn
  exact (hn hp).elim

theorem alone_mixture {X : Type*} [MeasurableSpace X] {m : Measure X} [IsProbabilityMeasure m]
    {κ : Kernel X C.Pair} [IsMarkovKernel κ] [IsProbabilityMeasure π]
    (h : ∀ᵐ x ∂m, C.Alone (κ x) π) : C.Alone (κ ∘ₘ m) π := by
  intro f hf hi
  have : MeasurableEq C.Points := by have := C.std; infer_instance
  have hs : MeasurableSet {p : C.Air | p.2.1 ≠ p.2.2 → f p = 0} := by
    simp only [ne_eq,imp_iff_not_or,not_not,ofPred_or]
    exact (measurableSet_eq_fun measurable_snd.fst measurable_snd.snd).union
      (measurableSet_eq_fun hf measurable_const)
  apply (mixed_ae hs).mpr
  have ht (q : ℚ) : ∀ᵐ x ∂m, Hull.act C.ride C.engine q f =ᵐ[π.prod (κ x)] f := by
    have hm : Measurable (Hull.act C.ride C.engine q f) :=
      (C.engine_one q).1.mul (hf.comp (C.ride_meas q))
    exact (mixed_ae (measurableSet_eq_fun hm hf)).mp (hi q)
  filter_upwards [h,ae_all_iff.mpr ht] with x hx ha
  exact hx f hf ha


end PMix.Fixed.Fabric.Sheet
end
