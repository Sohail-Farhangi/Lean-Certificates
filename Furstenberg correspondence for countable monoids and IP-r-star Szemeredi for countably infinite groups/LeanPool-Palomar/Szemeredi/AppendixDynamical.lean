module

public import Szemeredi.AppendixComparison

/-! # Applying the simplex envelope to symbolic and arbitrary actions -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace Szemeredi
open Seeds Simplex
universe u v
attribute [local instance] Ultrafilter.mul

variable {k : ℕ} {δ b : ℝ}

/-- The seed representation in Section 4 gives the *same* lower bound
for the entire idempotent joining, without a loss in the parameter δ. -/
theorem Seeds.SeedModel.envelope {μ : ProbabilityMeasure (ShiftSpace k)}
    {p : Ultrafilter Gamma} (h : SeedModel μ p)
    (hd : δ ≤ (μ : Measure _).real (mainEvent k)) :
    Simplex.envelope k δ ≤ (tupleLimit μ p : Measure _).real (allMain k) := by
  obtain ⟨Ω,m₀,J,fin,m,ρ,ω,S,f,hm,cg,hρ,heq,hf,hr,hw⟩ := h
  have hf' : Measurable f :=
    Measurable.of_eval fun i => (hf i).mono (localField_le m hm _) le_rfl
  have hA := (isClopen_allMain k).isClosed.measurableSet
  have hw' : (ω : Measure Ω).real (f ⁻¹' allMain k) = (μ : Measure _).real (mainEvent k) := by
    rw [measureReal_def,← ProbabilityMeasure.map_apply' ω hf'.aemeasurable hA,hw,
      ProbabilityMeasure.map_apply' μ (continuous_diagonal k).measurable.aemeasurable hA,
      diagonal_preimage]
    rfl
  have hr' : (ρ : Measure Ω).real (f ⁻¹' allMain k) =
      (tupleLimit μ p : Measure _).real (allMain k) := by
    rw [measureReal_def,← ProbabilityMeasure.map_apply' ρ hf'.aemeasurable hA,hr]
    rfl
  let E (i : Fin (k+1)) := {x | f x i ∈ mainEvent k}
  have he : f ⁻¹' allMain k = ⋂ i, E i := by ext x; simp [allMain,E]
  rw [he] at hw' hr'
  rw [← hr']
  exact seed_bound m cg hm hρ S heq E (fun i =>
    hf i (isClopen_mainEvent k).isClosed.measurableSet) (hd.trans hw'.ge)

namespace Simplex

/-- The symbolic hypothesis needed for Proposition A.1. -/
def Comparison (k : ℕ) : Prop :=
  ∀ (μ : ProbabilityMeasure (ShiftSpace k)), ShiftInvariant μ →
    ∀ (p : Ultrafilter Gamma), p*p = p →
    ∀ δ, 0 < δ → δ ≤ (μ : Measure _).real (mainEvent k) →
      envelope k δ ≤ (tupleLimit μ p : Measure _).real (allMain k)

theorem comparison_of_realizable (h : Realizable k) : Comparison k :=
  fun μ hi p hp _ _ hd => (h μ hi p hp).envelope hd

theorem Comparison.words (h : Comparison k) (hd : 0 < δ) (hb : b < envelope k δ) :
    WordReturn k δ b :=
  wordReturn_of_limit hb fun μ hi hm p hp => ⟨_,h μ hi p hp _ hd hm,tendsto_corner μ p⟩

/-- Once the symbolic threshold holds, the group can have arbitrary cardinality
and the underlying probability space requires no regularity assumption. -/
theorem Comparison.limit (h : Comparison k) (hd : 0 < δ)
    {G : Type u} [Group G] {X : Type v} [MeasurableSpace X] (P : PSystem k G X)
    {A : Set X} (ha : MeasurableSet A) (hm : δ ≤ P.μ.real A)
    (p : Ultrafilter G) (hp : p*p = p) :
    ∃ c : ℝ, envelope k δ ≤ c ∧ Tendsto (P.corr A) p (𝓝 c) := by
  obtain ⟨c,hc⟩ := P.limit_event (P.corner A) p
  change Tendsto (P.corr A) p (𝓝 c) at hc
  refine ⟨c,?_,hc⟩
  by_contra! hh
  obtain ⟨r,_,t,ht,hu⟩ := uniformIPAt.{u,v} (h.words hd hh)
  have he : ∀ᶠ g in (p : Filter G), t < P.corr A g :=
    (hu G X P A ha hm).mem_idempotent p hp
  exact ht.not_ge (ge_of_tendsto hc (he.mono fun _ hg => hg.le))

theorem Comparison.threshold (h : Comparison k) (hd : 0 < δ) (hb : b < envelope k δ) :
    ∃ r : ℕ, 0 < r ∧ ∀ (G : Type u) [Group G] [Countable G]
      (X : Type v) [MeasurableSpace X] (P : PSystem k G X) (A : Set X),
      MeasurableSet A → δ ≤ P.μ.real A →
      IPstar r (above (P.corr A) b) ∧ lower r ≤ dmp (above (P.corr A) b) :=
  densityRankAt (h.words hd hb)

end Simplex
end Szemeredi
