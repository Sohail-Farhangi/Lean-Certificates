module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Order.Preorder.Finite

/-! # Recurrence for the finite coefficient obstruction

No genericity assumption depending on the source point is needed. Recur to a
visited target with a maximal set of nonzero entries in the finite menu of
coefficient expressions. Near that target all those entries remain nonzero,
so maximality forces all other entries to stay zero at the returning times.
This avoids selecting a minimal essential subspace. It also works for
nonergodic finite measure preserving systems.
-/

@[expose] public section

open Filter Set MeasureTheory TopologicalSpace
open scoped Topology

namespace IET.Coefficient

variable {Y : Type*} [TopologicalSpace Y]

/-- Every observed target in this stratum can be revisited arbitrarily
closely within the stratum. -/
def Revisits (C : Set ℕ) (u : ℕ → Y) : Prop :=
  ∀ m ∈ C, ∀ s ∈ 𝓝 (u m), ∃ᶠ n in atTop, n ∈ C ∧ u n ∈ s

/-- An orbit hitting a measurable set once almost surely hits it infinitely
often: its first-hit saturation differs from any pullback by a null set. -/
theorem recurrent_hits {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {S : X → X} (hS : MeasurePreserving S μ μ) {A : Set X} (hA : MeasurableSet A) :
    ∀ᵐ x ∂μ, ∀ k, S^[k] x ∈ A → ∃ᶠ n in atTop, S^[n] x ∈ A := by
  let V := ⋃ n : ℕ, S^[n] ⁻¹' A
  have hV : MeasurableSet V := MeasurableSet.iUnion fun n => hA.preimage (hS.measurable.iterate n)
  have hin (k : ℕ) : S^[k] ⁻¹' V =ᵐ[μ] V := by
    have hsub : S^[k] ⁻¹' V ⊆ V := by
      intro x hx
      obtain ⟨n, hn⟩ := mem_iUnion.mp (show S^[k] x ∈ V from hx)
      exact mem_iUnion.mpr ⟨n+k, by rw [Function.iterate_add]; exact hn⟩
    exact ae_eq_of_ae_subset_of_measure_ge hsub.eventuallySubset
      ((hS.iterate k).measure_preimage hV.nullMeasurableSet).ge
      (hV.preimage (hS.measurable.iterate k)).nullMeasurableSet (measure_ne_top _ _)
  filter_upwards [ae_all_iff.mpr hin] with x hx
  intro k hk
  have hxV : x ∈ V := mem_iUnion.mpr ⟨k, hk⟩
  rw [frequently_atTop]
  intro m
  have hxm : x ∈ S^[m] ⁻¹' V := (hx m).symm ▸ hxV
  obtain ⟨n, hn⟩ := mem_iUnion.mp (show S^[m] x ∈ V from hxm)
  exact ⟨n+m, Nat.le_add_left _ _, by rw [Function.iterate_add_apply]; exact hn⟩

/-- The full-measure set here is independent of the finite menu of
continuous functions that will be chosen *after* fixing the source. -/
theorem revisits_ae {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {S : X → X} (hS : MeasurePreserving S μ μ)
    [MeasurableSpace Y] [OpensMeasurableSpace Y] [SecondCountableTopology Y]
    {A : Set X} (hA : MeasurableSet A) {a : X → Y} (ha : Measurable a) :
    ∀ᵐ x ∂μ, Revisits {n | S^[n] x ∈ A} (fun n => a (S^[n] x)) := by
  have hrec : ∀ s ∈ countableBasis Y, ∀ᵐ x ∂μ, ∀ k, S^[k] x ∈ A ∩ a ⁻¹' s →
      ∃ᶠ n in atTop, S^[n] x ∈ A ∩ a ⁻¹' s := fun _ hs =>
    recurrent_hits hS
      (hA.inter (ha (isOpen_of_mem_countableBasis hs).measurableSet))
  filter_upwards [(ae_ball_iff (countable_countableBasis Y)).mpr hrec] with x hx
  intro m hm s hs
  obtain ⟨v, hv, hmv, hvs⟩ := (isBasis_countableBasis Y).mem_nhds_iff.mp hs
  exact (hx v hv m ⟨hm, hmv⟩).mono fun _ hn => ⟨hn.1, hvs hn.2⟩

/-- The scalar multiplier escapes in absolute value. -/
def Escapes (c : ℕ → ℂ) : Prop :=
  Tendsto (fun n => ‖c n‖) atTop (𝓝 0) ∨ Tendsto (fun n => ‖c n‖) atTop atTop

/-- A finite menu of continuous coefficients cannot support an identity
with an escaping scalar on every sufficiently late visit. -/
theorem Revisits.obstruction {C : Set ℕ} {u : ℕ → Y} (hr : Revisits C u) (hC : C.Nonempty)
    {ι : Type*} [Finite ι] {F : ι → Y → ℂ} (hF : ∀ i, Continuous (F i))
    {c : ℕ → ℂ} (hc : Escapes c)
    (hid : ∀ᶠ n in atTop, n ∈ C → ∃ i j, F i (u n) ≠ 0 ∧ F i (u n) = c n * F j (u n)) :
    False := by
  let D (y : Y) : Set ι := {i | F i y ≠ 0}
  obtain ⟨m, hm, hmax⟩ := Set.Finite.exists_maximalFor' (D ∘ u) C (Set.toFinite _) hC
  let z := u m
  have hnon : ∀ᶠ y in 𝓝 z, D z ⊆ D y := by
    have hall : ∀ᶠ y in 𝓝 z, ∀ i : D z, F i y ≠ 0 :=
      eventually_all.mpr fun i => ((hF i).tendsto z).eventually_ne i.property
    exact hall.mono fun _ hy i hi => hy ⟨i, hi⟩
  let l := 𝓝 z ×ˢ (atTop : Filter ℕ)
  have hterm (i : D z) : Tendsto (fun t : Y × ℕ => F i t.1) l (𝓝 (F i z)) :=
    ((hF i).tendsto z).comp tendsto_fst
  have hsep : ∀ᶠ t in l, ∀ i j : D z, F i t.1 ≠ c t.2 * F j t.1 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    rcases hc with hzero | hinf
    · have ht : Tendsto (fun t : Y × ℕ => c t.2) l (𝓝 0) :=
        (tendsto_zero_iff_norm_tendsto_zero.mpr hzero).comp tendsto_snd
      have hne : F i z - 0 * F j z ≠ 0 := by simpa using (show F i z ≠ 0 from i.property)
      exact (((hterm i).sub (ht.mul (hterm j))).eventually_ne hne).mono
        fun _ h => sub_ne_zero.mp h
    · have ht : Tendsto (fun t : Y × ℕ => (c t.2)⁻¹) l (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        simp only [norm_inv]
        exact (tendsto_inv_atTop_zero.comp hinf).comp tendsto_snd
      have hne : F j z - 0 * F i z ≠ 0 := by simpa using (show F j z ≠ 0 from j.property)
      filter_upwards [((hterm j).sub (ht.mul (hterm i))).eventually_ne hne,
        (hterm i).eventually_ne (show F i z ≠ 0 from i.property)] with t hn hi
      intro heq
      have hcn : c t.2 ≠ 0 := left_ne_zero_of_mul (heq ▸ hi : c t.2 * F j t.1 ≠ 0)
      apply hn
      rw [heq, inv_mul_cancel_left₀ hcn, sub_self]
  obtain ⟨p, hp, q, hq, hpq⟩ := eventually_prod_iff.mp hsep
  obtain ⟨n, ⟨hn, hpn, hsub⟩, hqn, heq⟩ :=
    ((hr m hm _ (hp.and hnon)).and_eventually (hq.and hid)).exists
  obtain ⟨i, j, hi, hij⟩ := heq hn
  have hj : F j (u n) ≠ 0 := right_ne_zero_of_mul (hij ▸ hi : c n * F j (u n) ≠ 0)
  have hback : D (u n) ⊆ D z := hmax hn hsub
  exact hpq hpn hqn ⟨i, hback hi⟩ ⟨j, hback hj⟩ hij

end IET.Coefficient
