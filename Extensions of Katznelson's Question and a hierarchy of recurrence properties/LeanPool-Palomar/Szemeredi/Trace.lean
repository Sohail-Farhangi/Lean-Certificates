module
public import Szemeredi.GridCode

/-!
# Origin recovery and the trace at a witness

Given the equality in law of label arrays in Section 4, transfer the
recovery event to the witness. Conditional independence of the output
from the auxiliaries given W is expressed in projection form. Under
this hypothesis the origin label is a function of W. The projection
identity then gives the conditional law at the entrance.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace

namespace Szemeredi.Seeds

variable {Ω Ω' J : Type*} [m₀ : MeasurableSpace Ω] [m₀' : MeasurableSpace Ω']
  {μ : Measure Ω} {ν : Measure Ω'}

/-- Determination from the punctured array transfers across equality of laws. -/
theorem recover_same_law (X : J → Ω → Bool) (Y : J → Ω' → Bool) (o : J)
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hl : μ.map (fun x i => X i x) = ν.map (fun x i => Y i x))
    (h : ∃ A, MeasurableSet[punctured X o] A ∧ ∀ᵐ x ∂μ, x ∈ A ↔ X o x = true) :
    ∃ B, MeasurableSet[punctured Y o] B ∧ ∀ᵐ y ∂ν, y ∈ B ↔ Y o y = true := by
  let p := fun (z : J → Bool) (j : {j // j ≠ o}) => z j
  let a := fun x i => X i x
  let b := fun y i => Y i y
  have hm : punctured X o ≤ MeasurableSpace.comap (p ∘ a) inferInstance := by
    refine iSup_le fun j => iSup_le fun hj => ?_
    exact comap_le_comap_of_eq_comp (fun z => z ⟨j, hj⟩) (measurable_pi_apply _) rfl
  obtain ⟨A, hA, ha⟩ := h
  obtain ⟨D, hD, rfl⟩ := measurableSet_comap.mp (hm _ hA)
  have hD' : MeasurableSet {z : J → Bool | p z ∈ D} :=
    (Measurable.of_eval fun _ => measurable_pi_apply _) hD
  have hE : MeasurableSet {z : J → Bool | z o = true} :=
    (show Measurable (fun z : J → Bool => z o) from measurable_pi_apply o)
      (measurableSet_singleton true)
  have hF : MeasurableSet {z : J → Bool | p z ∈ D ↔ z o = true} := hD'.iff hE
  have hp : Measurable[punctured Y o] (p ∘ b) := by
    let _ : MeasurableSpace Ω' := punctured Y o
    rw [measurable_pi_iff]
    exact fun j => measurable_punctured Y o j.prop
  refine ⟨(p ∘ b) ⁻¹' D, hp hD, ?_⟩
  have h₁ : Measurable a := Measurable.of_eval hX
  have h₂ : Measurable b := Measurable.of_eval hY
  exact (ae_map_iff h₂.aemeasurable hF).mp
    (hl ▸ (ae_map_iff h₁.aemeasurable hF).mpr ha)

variable [IsProbabilityMeasure ν]

/-- An event read off from the auxiliary variables and W, and whose
conditional probability given both already depends only on W, is itself
W-measurable modulo null sets. -/
theorem trace_event (m r : MeasurableSpace Ω') (hr : r ≤ m₀')
    {A : Set Ω'} (hA : ∃ B, MeasurableSet[r] B ∧ ∀ᵐ y ∂ν, y ∈ B ↔ y ∈ A)
    (hproj : ν[A.indicator (1 : Ω' → ℝ) | r] =ᵐ[ν] ν[A.indicator (1 : Ω' → ℝ) | m]) :
    ∃ B, MeasurableSet[m] B ∧ ∀ᵐ y ∂ν, y ∈ B ↔ y ∈ A := by
  obtain ⟨B, hB, hb⟩ := hA
  have he : A.indicator (1 : Ω' → ℝ) =ᵐ[ν] B.indicator (1 : Ω' → ℝ) := by
    filter_upwards [hb] with y hy
    by_cases h : y ∈ B
    · rw [indicator_of_mem (hy.mp h), indicator_of_mem h]
    · rw [indicator_of_notMem (mt hy.mpr h), indicator_of_notMem h]
  have hh := (condExp_congr_ae (m := r) he).symm.trans hproj
  rw [condExp_of_stronglyMeasurable (μ := ν) (f := B.indicator (1 : Ω' → ℝ)) hr
    (stronglyMeasurable_const.indicator hB) ((integrable_const _).indicator (hr _ hB))] at hh
  refine ⟨(ν[A.indicator (1 : Ω' → ℝ) | m]) ⁻¹' {1},
    stronglyMeasurable_condExp.measurable (measurableSet_singleton (1 : ℝ)), ?_⟩
  filter_upwards [hh, hb] with y hy hz
  change ν[A.indicator (1 : Ω' → ℝ) | m] y = 1 ↔ y ∈ A
  rw [← hy, ← hz]
  by_cases h : y ∈ B <;> simp [h]

/-- Countably many binary tests give one simultaneous measurable trace. -/
theorem trace_bits {W I : Type*} [MeasurableSpace W] [Countable I] (w : Ω' → W)
    (r : MeasurableSpace Ω') (hr : r ≤ m₀') (D : Ω' → I → Bool)
    (hD : ∀ i, ∃ B, MeasurableSet[r] B ∧ ∀ᵐ y ∂ν, y ∈ B ↔ D y i = true)
    (hproj : ∀ i, ν[{y | D y i = true}.indicator (1 : Ω' → ℝ) | r] =ᵐ[ν]
      ν[{y | D y i = true}.indicator (1 : Ω' → ℝ) | MeasurableSpace.comap w inferInstance]) :
    ∃ d : W → I → Bool, Measurable d ∧ D =ᵐ[ν] d ∘ w := by
  classical
  have ha : ∀ i, ∃ C : Set W, MeasurableSet C ∧ ∀ᵐ y ∂ν, w y ∈ C ↔ D y i = true := by
    intro i
    obtain ⟨A, hA, he⟩ := @trace_event Ω' m₀' ν _
      (MeasurableSpace.comap w inferInstance) r hr {y | D y i = true} (hD i) (hproj i)
    obtain ⟨C, hC, rfl⟩ := measurableSet_comap.mp hA
    exact ⟨C, hC, he⟩
  choose C hC hc using ha
  refine ⟨fun w i => if w ∈ C i then true else false, Measurable.of_eval fun i =>
    Measurable.ite (hC i) measurable_const measurable_const, ?_⟩
  filter_upwards [ae_all_iff.mpr hc] with y hy
  funext i
  simp only [Function.comp_apply, hy i]
  cases D y i <;> simp

/-- Passage from the graph projection identity for an event (or any
integrable test) to evaluation at the measurable trace. -/
theorem entrance {W L : Type*} [MeasurableSpace W] [MeasurableSpace L]
    {w : Ω' → W} (hw : Measurable w) {D : Ω' → L} {d : W → L}
    (hd : Measurable d) (he : D =ᵐ[ν] d ∘ w)
    {f : Ω' → ℝ} {K : L → ℝ} (hK : Measurable K) (hi : Integrable (K ∘ D) ν)
    (h : ν[f | MeasurableSpace.comap w inferInstance] =ᵐ[ν]
        ν[K ∘ D | MeasurableSpace.comap w inferInstance]) :
    ν[f | MeasurableSpace.comap w inferInstance] =ᵐ[ν] K ∘ d ∘ w := by
  have he' : K ∘ D =ᵐ[ν] K ∘ d ∘ w := he.mono fun _ hx => congrArg K hx
  have hm : Measurable[MeasurableSpace.comap w inferInstance] (K ∘ d ∘ w) :=
    hK.comp (hd.comp (comap_measurable w))
  have ht := h.trans (condExp_congr_ae he')
  rwa [condExp_of_stronglyMeasurable hw.comap_le hm.stronglyMeasurable (hi.congr he')] at ht

end Szemeredi.Seeds
