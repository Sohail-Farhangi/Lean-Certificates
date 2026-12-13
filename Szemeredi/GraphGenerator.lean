module
public import Szemeredi.GraphFactor
public import Szemeredi.ArrayRelative

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

/-! # Testing operators on a generating family of sets -/

variable {X : Type*} [m : MeasurableSpace X]

structure Generator (C : Set (Set X)) : Prop where
  generate : m = MeasurableSpace.generateFrom C
  pi : IsPiSystem C
  univ_mem : univ ∈ C

variable {C : Set (Set X)} (h : Generator C) (μ : ProbabilityMeasure X)

include h in
theorem Generator.meas {A : Set X} (ha : A ∈ C) : MeasurableSet A := by
  have hsub : MeasurableSpace.generateFrom C ≤ m := h.generate.ge
  exact hsub _ (MeasurableSpace.measurableSet_generateFrom ha)

theorem all_generator : Generator {A : Set X | MeasurableSet A} :=
  ⟨le_antisymm (by intro A ha; apply MeasurableSpace.measurableSet_generateFrom; exact ha)
    (MeasurableSpace.generateFrom_le fun _ ha => ha),
    fun _ h₁ _ h₂ _ => MeasurableSet.inter h₁ h₂,MeasurableSet.univ⟩

theorem mark_norm {A : Set X} (ha : MeasurableSet A) : ‖mark μ ha‖ ≤ 1 := by
  have h : ⟪mark μ ha,mark μ ha⟫ = (μ : Measure X).real (A ∩ A) :=
    L2.real_inner_indicatorConstLp_one_indicatorConstLp_one ha ha
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith [h.le.trans measureReal_le_one]

theorem Generator.zero (f : Hilb μ)
    (hz : ∀ A, ∀ ha : A ∈ C, ⟪mark μ (h.meas ha), f⟫ = 0) : f = 0 := by
  have hi := (Lp.memLp f).integrable (by norm_num)
  have h0 (A) (ha : A ∈ C) : ∫ x in A, f x ∂(μ : Measure X) = 0 :=
    (L2.inner_indicatorConstLp_one (h.meas ha) (measure_ne_top _ _) f).symm.trans (hz A ha)
  have ht : (∫ x, f x ∂(μ : Measure X)) = 0 := by simpa using h0 _ h.univ_mem
  have hall := Seeds.extend_zero le_rfl h.generate h.pi hi ht h0
  exact Lp.ext ((hi.ae_eq_zero_of_forall_setIntegral_eq_zero
    fun s hs _ => hall s hs).trans (Lp.coeFn_zero ℝ 2 _).symm)

theorem Generator.induct {P : Hilb μ → Prop}
    (initial : ∀ A, ∀ ha : A ∈ C, P (mark μ (h.meas ha)))
    (add : ∀ f g, P f → P g → P (f+g))
    (scale : ∀ (a : ℝ) f, P f → P (a • f))
    (closed : IsClosed {f | P f}) (x : Hilb μ) : P x := by
  let S : Submodule ℝ (Hilb μ) :=
    { carrier := {f | P f}
      zero_mem' := by simpa using scale 0 _ (initial _ h.univ_mem)
      add_mem' := fun {f g} hf hg => add f g hf hg
      smul_mem' := fun a f hf => scale a f hf }
  have hc : S.topologicalClosure = ⊤ := by
    apply Submodule.topologicalClosure_eq_top_iff.mpr
    apply eq_bot_iff.mpr
    intro v hv
    apply (Submodule.mem_bot ℝ).mpr
    exact h.zero μ v fun A ha => (Submodule.mem_orthogonal S v).mp hv _ (initial A ha)
  have hx : x ∈ S.topologicalClosure := by rw [hc]; trivial
  exact S.topologicalClosure_minimal le_rfl closed hx

theorem Generator.ext {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {P Q : Hilb μ →L[ℝ] Y} (he : ∀ A, ∀ ha : A ∈ C, P (mark μ (h.meas ha)) =
    Q (mark μ (h.meas ha))) : P = Q := by
  apply ContinuousLinearMap.ext
  exact h.induct μ (P := fun f => P f = Q f) he
    (fun f g hf hg => by rw [map_add,map_add,hf,hg])
    (fun a f hf => by rw [map_smul,map_smul,hf]) (isClosed_eq P.continuous Q.continuous)

end Szemeredi.Graph
