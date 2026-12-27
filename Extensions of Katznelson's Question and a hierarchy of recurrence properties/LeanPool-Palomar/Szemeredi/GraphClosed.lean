module
public import Szemeredi.GraphImplement
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

open scoped symmDiff
/-! # Approximation of measurable bits by observable sets -/

variable {Ω I Z : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] [BorelSpace Ω]
  {μ : I → ProbabilityMeasure Ω}

theorem Test.biUnion {J : Type*} (F : Finset J) {E : J → Set Ω}
    (h : ∀ j ∈ F, Test μ (E j)) : Test μ (⋃ j ∈ F, E j) := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using (Test.clopen μ isClopen_empty)
  | @insert a F ha ih =>
    rw [Finset.set_biUnion_insert]
    exact (h a (Finset.mem_insert_self _ _)).union (ih fun j hj =>
      h j (Finset.mem_insert_of_mem hj))

omit [BorelSpace Ω] in
theorem Test.mismatch {A B : Set Ω} (ha : Test μ A) (hb : Test μ B) :
    Test μ {z | ¬ (z ∈ A ↔ z ∈ B)} := by
  have h : {z | ¬ (z ∈ A ↔ z ∈ B)} = (A ∩ Bᶜ) ∪ (B ∩ Aᶜ) := by
    ext x
    simp only [mem_ofPred_eq,mem_union,mem_inter_iff,mem_compl_iff]
    tauto
  rw [h]
  exact (ha.inter hb.compl).union (hb.inter ha.compl)

theorem Test.read_bits {J : Type*} [Fintype J] {x : Ω → J → Bool}
    (h : ∀ j, Test μ {z | x z j = true}) (A : Set (J → Bool)) : Test μ (x ⁻¹' A) := by
  classical
  let F := A.toFinite.toFinset
  rw [show x ⁻¹' A = ⋃ a ∈ F, ⋂ j ∈ (Finset.univ : Finset J), {z | x z j = a j} by
    ext z
    simp [F,← funext_iff]]
  apply Test.biUnion
  intro a _
  apply Test.biInter
  intro j _
  cases a j
  · simpa [Set.compl_ofPred] using (h j).compl
  · exact h j

variable [m : MeasurableSpace Z]
def observed (f : Ω → Z) (ν : Bool → I → ProbabilityMeasure Ω) : Set (Set Z) :=
  {A | MeasurableSet A ∧ ∀ b, Test (ν b) (f ⁻¹' A)}

theorem observed_algebra (f : Ω → Z) (ν : Bool → I → ProbabilityMeasure Ω) :
    IsSetAlgebra (observed f ν) := by
  refine ⟨⟨.empty,fun _ => ?_⟩,fun _ ha => ⟨ha.1.compl,fun b => (ha.2 b).compl⟩,
    fun _ _ ha hb => ⟨ha.1.union hb.1,fun b => (ha.2 b).union (hb.2 b)⟩⟩
  exact Test.clopen _ isClopen_empty

theorem bit_approx {f : Ω → Z} {ν : Bool → I → ProbabilityMeasure Ω}
    (h : m = MeasurableSpace.generateFrom (observed f ν)) (σ : Measure Z)
    [IsFiniteMeasure σ] {A : Set Z} (ha : MeasurableSet A) :
    ∃ U : ℕ → Set Z, (∀ n, U n ∈ observed f ν) ∧
      Tendsto (fun n => σ.real (A ∆ U n)) atTop (𝓝 0) := by
  have hd := Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite σ
    (observed_algebra f ν) h
  choose U hu _ he using fun n : ℕ => hd.fin_meas_approx ha (measure_ne_top _ _)
    (1 / ((n : ℝ) + 1)) (by positivity)
  refine ⟨U,hu,tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (fun _ => measureReal_nonneg) ?_⟩
  exact fun n => ((ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mp (he n)).le


theorem tendsto_iterated {N S : Type*} {L : Filter N} {U : Filter S}
    {f : N × S → ℝ} {g : N → ℝ} {c : ℝ}
    (h : ∀ n, Tendsto (fun s => f (n,s)) U (𝓝 (g n))) (k : Tendsto g L (𝓝 c)) :
    Tendsto f (L.curry U) (𝓝 c) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  apply eventually_curry_iff.mpr
  filter_upwards [Metric.tendsto_nhds.mp k _ (half_pos hε)] with n hn
  filter_upwards [Metric.tendsto_nhds.mp (h n) _ (half_pos hε)] with s hs
  exact (dist_triangle _ (g n) _).trans_lt ((add_lt_add hs hn).trans_eq (add_halves ε))

theorem neBot_curry {N S : Type*} (L : Filter N) (U : Filter S) [L.NeBot] [U.NeBot] :
    (L.curry U).NeBot := by
  apply Filter.neBot_iff.mpr
  intro he
  have h : ∀ᶠ _ in (L.curry U), False := he.symm ▸ eventually_bot
  exact (eventually_curry_iff.mp h).exists.choose_spec.exists.choose_spec

end Szemeredi.Graph
