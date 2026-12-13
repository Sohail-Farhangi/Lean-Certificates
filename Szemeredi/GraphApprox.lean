module
public import Szemeredi.Admissible

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology

namespace Szemeredi.Stationary.Tests
/-! # Passing from finite simultaneous experiments to a single ultrafilter -/

variable {M G I J L : Type*} [Semigroup M] [Semigroup G] (D : Tests M G I J L)
    (p : Ultrafilter G)

def FiniteTests : Prop :=
  ∀ A ∈ p, ∀ (F : Finset I) (K : Finset (L × J)) (ε : ℝ), 0 < ε →
    ∃ s, D.time s ∈ A ∧ (∀ i ∈ F, D.error i s < ε) ∧
    ∀ j ∈ K, dist (D.evaluate j.1 j.2 s) (D.target j.2) < ε

theorem finite_of_mem {q : Ultrafilter M} (hq : q ∈ D.admissible p) : D.FiniteTests p := by
  intro A ha F K ε hε
  rcases hq with ⟨⟨ht,he⟩,hv⟩
  change q.map D.time = p at ht
  have hA : ∀ᶠ s in (q : Filter M), D.time s ∈ A := by
    rw [← ht] at ha
    exact ha
  have hF : ∀ᶠ s in (q : Filter M), ∀ i ∈ F, D.error i s < ε := by
    apply (eventually_all_finset F).mpr
    intro i _
    have t : Tendsto (D.error i) (q : Filter M) (𝓝 0) := mem_iInter.mp he i
    exact t.eventually (gt_mem_nhds hε)
  have hK : ∀ᶠ s in (q : Filter M), ∀ j ∈ K,
      dist (D.evaluate j.1 j.2 s) (D.target j.2) < ε := by
    apply (eventually_all_finset K).mpr
    intro j _
    exact Metric.tendsto_nhds.mp (mem_iInter₂.mp hv j.1 j.2) ε hε
  exact (hA.and (hF.and hK)).exists

theorem mem_of_finite (h : D.FiniteTests p) : (D.admissible p).Nonempty := by
  classical
  let E := {A : Set G // A ∈ p}
  let T := Finset E × Finset I × Finset (L × J) × (Ioi (0 : ℝ))ᵒᵈ
  let : Nonempty (Ioi (0 : ℝ)) := ⟨⟨1,zero_lt_one⟩⟩
  let U := Ultrafilter.of (atTop : Filter T)
  let tol (t : T) := (OrderDual.ofDual t.2.2.2).val
  have H (t : T) := h (⋂ a ∈ t.1, a.val) ((biInter_finset_mem t.1).mpr fun a _ => a.property)
    t.2.1 t.2.2.1 (tol t) (OrderDual.ofDual t.2.2.2).property
  choose s hs he hv using H
  refine ⟨U.map s,⟨?_,mem_iInter.mpr fun i => ?_⟩,mem_iInter₂.mpr fun l j => ?_⟩
  · apply Ultrafilter.coe_le_coe.mp
    intro A ha
    let a : E := ⟨A,ha⟩
    have hu := (eventually_ge_atTop (({a},∅,∅,OrderDual.toDual ⟨1,zero_lt_one⟩) : T)).filter_mono
      (Ultrafilter.of_le _)
    show ∀ᶠ t in (U : Filter T), D.time (s t) ∈ A
    filter_upwards [hu] with t ht
    exact mem_iInter₂.mp (hs t) a (ht.1 (Finset.mem_singleton_self _))
  · change Tendsto (D.error i) _ _
    rw [Ultrafilter.coe_map,tendsto_map'_iff]
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hu := (eventually_ge_atTop ((∅,{i},∅,OrderDual.toDual ⟨ε,hε⟩) : T)).filter_mono
      (Ultrafilter.of_le _)
    filter_upwards [hu] with t ht
    rw [Real.dist_eq,sub_zero,Function.comp_apply,abs_of_nonneg (D.nonneg _ _)]
    exact (he t i (ht.2.1 (Finset.mem_singleton_self _))).trans_le ht.2.2.2
  · change Tendsto (D.evaluate l j) _ _
    rw [Ultrafilter.coe_map,tendsto_map'_iff]
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hu := (eventually_ge_atTop ((∅,∅,{(l,j)},OrderDual.toDual ⟨ε,hε⟩) : T)).filter_mono
      (Ultrafilter.of_le _)
    filter_upwards [hu] with t ht
    exact (hv t (l,j) (ht.2.2.1 (Finset.mem_singleton_self _))).trans_le ht.2.2.2

end Szemeredi.Stationary.Tests
