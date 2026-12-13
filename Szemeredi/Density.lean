module
public import Szemeredi.MixedDefs

/-! # Maximality, normalization and translation of measure-preserving density -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
namespace Szemeredi
variable {S : Type*} [Monoid S] [Countable S]

/-- Proposition 2.3. The compatibility test is needed only for patterns
whose event has positive measure. -/
theorem maximality {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (T : S → X → X) (h1 : ∀ x, T 1 x = x) (hm : ∀ s t x, T (s*t) x = T s (T t x))
    (mp : ∀ s, MeasurePreserving (T s) μ μ) {A : Set X} (hA : MeasurableSet A)
    {B : Set S} (hc : ∀ F : Finset S, F.Nonempty →
       0 < μ.real (⋂ s ∈ F, T s ⁻¹' A) → ∃ t, ∀ s ∈ F, s * t ∈ B) :
    μ.real A ≤ dmp B := by
  classical
  let I := {F : Finset S // ¬ ∃ t, ∀ a ∈ F, a * t ∈ B}
  let bad (i : I) := ⋂ s ∈ i.val, T s ⁻¹' A
  have hbad (i : I) : μ (bad i) = 0 := by
    have hn : i.val.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by
      intro h
      exact i.property ⟨1, by simp [h]⟩)
    apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    exact le_antisymm (le_of_not_gt fun h => i.property (hc i.val hn h)) measureReal_nonneg
  let good := (⋃ i, bad i)ᶜ
  have hgood : MeasurableSet good :=
    (MeasurableSet.iUnion fun i => MeasurableSet.biInter i.val.countable_toSet
      fun s _ => (mp s).measurable hA).compl
  have hg : ∀ᵐ x ∂μ, x ∈ good := by
    rw [ae_iff]
    change μ goodᶜ = 0
    rw [show goodᶜ = ⋃ i, bad i from compl_compl _]
    exact measure_iUnion_null hbad
  let f (x : X) : hull B := by
    by_cases hx : x ∈ good
    · exact ⟨fun s => A.boolIndicator (T s x), by
        intro F hF
        by_contra hn
        exact hx (mem_iUnion.mpr ⟨⟨F, hn⟩,
          mem_iInter₂.mpr fun s hs => (A.mem_iff_boolIndicator _).mpr (hF s hs)⟩)⟩
    · exact emptyPoint B
  have f_eq (x : X) (hx : x ∈ good) : (f x).val = fun s => A.boolIndicator (T s x) := by
    simp only [f,dite_eq_left hx]
  have hf : Measurable f := by
    have hval : (fun x => (f x).val) = good.piecewise
        (fun x s => A.boolIndicator (T s x)) (fun _ => (emptyPoint B).val) := by
      funext x
      by_cases hx : x ∈ good <;> simp [f, hx]
    have hv : Measurable (fun x => (f x).val) := by
      rw [hval]
      exact Measurable.piecewise hgood (Measurable.of_eval fun s =>
        (bool_meas hA).comp (mp s).measurable) measurable_const
    exact hv.subtype_mk
  let ν := μ.toProbabilityMeasure.map f
  have hi : Invariant ν := by
    intro s
    have hcomm : shift B s ∘ f =ᵐ[μ] f ∘ T s := by
      filter_upwards [hg, (mp s).quasiMeasurePreserving.ae hg] with x hx hs
      apply Subtype.ext
      funext a
      change (f x).val (a * s) = (f (T s x)).val a
      simp only [f_eq x hx, f_eq _ hs, hm]
    have hs := (continuous_shift B s).measurable
    refine ⟨hs, ?_⟩
    change (μ.map f).map (shift B s) = μ.map f
    rw [Measure.map_map hs hf, Measure.map_congr hcomm, ← Measure.map_map hf (mp s).measurable,
      (mp s).map_eq]
  have hev : f ⁻¹' hit B =ᵐ[μ] A := by
    filter_upwards [hg] with x hx
    apply propext
    change (f x).val 1 = true ↔ x ∈ A
    simp only [f_eq x hx, h1]
    exact (A.mem_iff_boolIndicator x).symm
  refine le_trans ?_ (le_dmp ν hi)
  change _ ≤ (μ.map f).real (hit B)
  rw [← measureReal_congr hev, Measure.real, Measure.real,
    Measure.map_apply hf (hit_clopen B).isClosed.measurableSet]


theorem canonical {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (T : S → X → X) (h1 : ∀ x, T 1 x = x) (hm : ∀ s t x, T (s*t) x = T s (T t x))
    (mp : ∀ s, MeasurePreserving (T s) μ μ) {A : Set X} (hA : MeasurableSet A)
    (d : Set S → ℝ) (h0 : d ∅ = 0) {B : Set S} (hB : d B ≤ μ.real A)
    (hc : ∀ F : Finset S, F.Nonempty → μ.real (⋂ s ∈ F, T s ⁻¹' A) ≤
      d {t | ∀ s ∈ F, s*t ∈ B}) : d B ≤ dmp B := by
  refine hB.trans (maximality μ T h1 hm mp hA ?_)
  intro F hf hp
  by_contra h
  have he : {t | ∀ s ∈ F, s*t ∈ B} = ∅ := eq_empty_iff_forall_notMem.mpr
    fun t ht => h ⟨t,ht⟩
  have hd := hp.trans_le (hc F hf)
  rw [he, h0] at hd
  exact (lt_irrefl _) hd

theorem dmp_right (B : Set S) (s : S) : dmp B ≤ dmp ((· * s) '' B) := by
  obtain ⟨μ,hi,hm,_⟩ := attaining B
  rw [← hm]
  apply name_bound (μ : Measure (hull B)) (shift B) (shift_one B) (shift_mul B) hi
    (hit_clopen B).isClosed.measurableSet
  intro x F hF
  obtain ⟨u,hu⟩ := x.property F (by
    intro a ha
    have hh := hF a ha
    change x.val (1 * a) = true at hh
    rwa [one_mul] at hh)
  exact ⟨u*s,fun a ha => ⟨a*u,hu a ha,mul_assoc a u s⟩⟩

theorem dmp_left (B : Set S) (s : S) : dmp B ≤ dmp ((s * ·) ⁻¹' B) := by
  obtain ⟨μ,hi,hm,_⟩ := attaining B
  have h := pattern_bound μ hi (fun _ : Unit => s) Finset.univ
  simp only [Finset.mem_univ, iInter_const, forall_const] at h
  have he := (hi s).measureReal_preimage (hit_clopen B).isClosed.measurableSet.nullMeasurableSet
  rw [he,hm] at h
  exact h

theorem dmp_right_unit (B : Set S) (s : Sˣ) :
    dmp ((· * (s : S)) '' B) = dmp B := by
  refine le_antisymm ((dmp_right _ (↑s⁻¹ : S)).trans (dmp_mono ?_)) (dmp_right _ _)
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  simpa [mul_assoc] using hx

theorem dmp_left_unit (B : Set S) (s : Sˣ) :
    dmp (((s : S) * ·) ⁻¹' B) = dmp B := by
  refine le_antisymm ((dmp_left _ (↑s⁻¹ : S)).trans (dmp_mono ?_)) (dmp_left _ _)
  intro x hx
  simpa [← mul_assoc] using hx


@[simp] theorem dmp_empty : dmp (∅ : Set S) = 0 := by
  obtain ⟨μ,_,hm,_⟩ := attaining (∅ : Set S)
  have h : hit (∅ : Set S) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨u,hu⟩ := x.property {1} (by simpa using (show x.val 1 = true from hx))
    exact hu 1 (by simp)
  rw [← hm, h, measureReal_empty]

def RightThick (B : Set S) : Prop :=
  ∀ F : Finset S, ∃ t, ∀ a ∈ F, a*t ∈ B

theorem dmp_one_iff (B : Set S) : dmp B = 1 ↔ RightThick B := by
  constructor
  · intro h
    obtain ⟨μ,hi,hm,_⟩ := attaining B
    have he : ∀ᵐ x ∂(μ : Measure (hull B)), ∀ s : S, x.val s = true := by
      apply ae_all_iff.mpr
      intro s
      have hv := (marginal hi s).trans (hm.trans h)
      have hs : MeasurableSet {x : hull B | x.val s = true} :=
        ((isClopen_discrete ({true} : Set Bool)).preimage
          ((continuous_apply s).comp continuous_subtype_val)).isClosed.measurableSet
      have hu := measureReal_add_measureReal_compl (μ := (μ : Measure (hull B))) hs
      rw [hv, probReal_univ, add_eq_left] at hu
      exact ae_iff.mpr ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp hu)
    obtain ⟨x,hx⟩ := he.exists
    exact fun F => x.property F fun a _ => hx a
  · intro ht
    let μ := Measure.dirac ()
    have hu : μ.real (univ : Set Unit) = 1 := probReal_univ
    refine le_antisymm (dmp_le_one B) (hu.ge.trans ?_)
    exact name_bound μ (fun _ => id) (fun _ => rfl) (fun _ _ _ => rfl)
      (fun _ => MeasurePreserving.id _) MeasurableSet.univ (fun _ F _ => ht F)

@[simp] theorem dmp_univ : dmp (univ : Set S) = 1 :=
  (dmp_one_iff _).mpr fun _ => ⟨1, fun _ _ => trivial⟩

end Szemeredi
