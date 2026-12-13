module

public import Szemeredi.Correspondence
public import Szemeredi.MixedDefs
public import Szemeredi.Amenable

/-! # Pullbacks of measure-preserving density by quotient maps

For the reverse inequality we take a cluster point of the translated image
laws. Positive cylinders are monotone along each principal right ideal. This
lets us identify the cluster point without choosing an enumeration of the monoid.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set MeasurableSpace Filter

namespace Szemeredi
variable {S H : Type*} [Monoid S] [Monoid H]

/-- Every two principal right ideals meet. -/
def RightReversible (H : Type*) [Monoid H] : Prop :=
  ∀ a b : H, ∃ x y : H, a * x = b * y

namespace QuotientLaw
variable {B : Set H}

/-- Positive cylinders determine the law on a hereditary hull. -/
def cyl (B : Set H) (F : Finset H) : Set (hull B) :=
  {x | ∀ a ∈ F, x.val a = true}

theorem clopen (F : Finset H) : IsClopen (cyl B F) := by
  have he : cyl B F = ⋂ a ∈ F, {x : hull B | x.val a = true} := by
    ext x
    simp [cyl]
  rw [he]
  exact isClopen_biInter_finset fun a _ =>
    (isClopen_discrete ({true} : Set Bool)).preimage
      ((continuous_apply a).comp continuous_subtype_val)

@[simp] theorem cyl_one (B : Set H) : cyl B {1} = hit B := by
  ext x
  simp [cyl, hit]

theorem cyl_pi (B : Set H) : IsPiSystem (range (cyl B)) := by
  classical
  rintro _ ⟨F, rfl⟩ _ ⟨K, rfl⟩ _
  refine ⟨F ∪ K, ?_⟩
  ext x
  simp only [cyl, mem_ofPred_eq, Finset.mem_union, mem_inter_iff]
  grind

variable [Countable H]

theorem cyl_generates (B : Set H) :
    (inferInstance : MeasurableSpace (hull B)) = generateFrom (range (cyl B)) := by
  apply le_antisymm
  · let m := generateFrom (range (cyl B))
    have hv : @Measurable (hull B) (H → Bool) m _ Subtype.val := by
      let : MeasurableSpace (hull B) := m
      refine Measurable.of_eval fun a => measurable_to_bool ?_
      have he : (fun x : hull B => x.val a) ⁻¹' {true} = cyl B {a} := by
        ext x
        simp [cyl]
      rw [he]
      exact measurableSet_generateFrom (mem_range_self _)
    exact hv.comap_le
  · refine generateFrom_le ?_
    rintro _ ⟨F, rfl⟩
    exact (clopen F).isClosed.measurableSet

/-- Equality on the positive cylinders forces equality on the Borel sigma algebra. -/
theorem cyl_ext (μ ν : ProbabilityMeasure (hull B))
    (h : ∀ F, (μ : Measure _).real (cyl B F) = (ν : Measure _).real (cyl B F)) :
    μ = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  refine ext_of_generate_finite _ (cyl_generates B) (cyl_pi B) ?_ (by simp)
  rintro _ ⟨F, rfl⟩
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp (h F)

def mass (F : Finset H) (μ : ProbabilityMeasure (hull B)) : ℝ :=
  (μ : Measure _).real (cyl B F)

theorem mass_cont (F : Finset H) :
    Continuous (mass (B := B) F) := by
  change Continuous (fun μ : ProbabilityMeasure (hull B) => (μ : Measure _).real (cyl B F))
  simp only [ProbabilityMeasure.measureReal_eq_coe_coeFn]
  apply NNReal.continuous_coe.comp
  rw [continuous_iff_continuousAt]
  intro μ
  exact ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto tendsto_id (clopen F)

def pushed (μ : ProbabilityMeasure (hull B)) (t : H) : ProbabilityMeasure (hull B) :=
  μ.map (shift B t)

theorem mass_push [DecidableEq H] (μ : ProbabilityMeasure (hull B)) (F : Finset H) (t : H) :
    mass F (pushed μ t) = mass (F.image (· * t)) μ := by
  have he : shift B t ⁻¹' cyl B F = cyl B (F.image (· * t)) := by
    ext x
    change (∀ a ∈ F, x.val (a * t) = true) ↔ _
    simp [cyl]
  have hm : MeasurePreserving (shift B t) (μ : Measure _) (pushed μ t) :=
    ⟨(continuous_shift B t).measurable, rfl⟩
  rw [mass, mass, ← he]
  exact (hm.measureReal_preimage (clopen F).isClosed.measurableSet.nullMeasurableSet).symm

theorem push_mul (μ : ProbabilityMeasure (hull B)) (s t : H) :
    pushed (pushed μ t) s = pushed μ (s * t) := by
  apply ProbabilityMeasure.toMeasure_injective
  change ((μ : Measure _).map (shift B t)).map (shift B s) =
    (μ : Measure _).map (shift B (s * t))
  rw [Measure.map_map (continuous_shift B s).measurable (continuous_shift B t).measurable,
    show shift B s ∘ shift B t = shift B (s * t) from funext fun x => (shift_mul B s t x).symm]

/-- A law stochastically dominated by every translate on positive cylinders
admits an invariant law with at least its identity marginal. -/
theorem invariant_above (hH : RightReversible H) (μ : ProbabilityMeasure (hull B))
    (hμ : ∀ t F, mass F μ ≤ mass F (pushed μ t)) :
    (μ : Measure _).real (hit B) ≤ dmp B := by
  classical
  let K : H → Set (ProbabilityMeasure (hull B)) :=
    fun t => closure (range fun u => pushed μ (t * u))
  have ha (t a : H) : K (t * a) ⊆ K t := by
    apply closure_mono
    rintro _ ⟨u, rfl⟩
    exact ⟨a * u, by simp only [mul_assoc]⟩
  have hd : Directed (· ⊇ ·) K := by
    intro s t
    obtain ⟨a, b, he⟩ := hH s t
    exact ⟨s * a, ha s a, he.symm ▸ ha t b⟩
  have hn (t : H) : (K t).Nonempty :=
    ⟨pushed μ (t * 1), subset_closure (mem_range_self 1)⟩
  obtain ⟨ν, hν⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    K hd hn (fun _ => isClosed_closure.isCompact) (fun _ => isClosed_closure)
  have hup (F : Finset H) (t : H) : mass F (pushed μ t) ≤ mass F ν := by
    have sub : K t ⊆ {ρ | mass F (pushed μ t) ≤ mass F ρ} := by
      refine closure_minimal ?_ (isClosed_le continuous_const (mass_cont F))
      rintro _ ⟨u, rfl⟩
      change mass F (pushed μ t) ≤ mass F (pushed μ (t * u))
      rw [← push_mul, mass_push, mass_push]
      exact hμ _ _
    exact sub (mem_iInter.mp hν t)
  have hlo (F : Finset H) (b : ℝ) (hb : ∀ t, mass F (pushed μ t) ≤ b) : mass F ν ≤ b := by
    have sub : K 1 ⊆ {ρ | mass F ρ ≤ b} := by
      refine closure_minimal ?_ (isClosed_le (mass_cont F) continuous_const)
      rintro _ ⟨u, rfl⟩
      exact hb _
    exact sub (mem_iInter.mp hν 1)
  have hinv (s : H) : pushed ν s = ν := by
    apply cyl_ext
    intro F
    change mass F (pushed ν s) = mass F ν
    rw [mass_push]
    apply le_antisymm
    · refine hlo _ _ fun t => ?_
      rw [← mass_push, push_mul]
      exact hup _ _
    · refine hlo _ _ fun t => ?_
      obtain ⟨a, b, he⟩ := hH t s
      calc
        mass F (pushed μ t) ≤ mass F (pushed μ (t*a)) := by
          rw [← push_mul, mass_push, mass_push]
          exact hμ _ _
        _ = mass (F.image (· * s)) (pushed μ b) := by rw [he, ← push_mul, mass_push]
        _ ≤ _ := hup _ _
  have hi : Invariant ν := fun s =>
    ⟨(continuous_shift B s).measurable, congrArg ProbabilityMeasure.toMeasure (hinv s)⟩
  have hle := (hμ 1 {1}).trans (hup _ _)
  simp only [mass, cyl_one] at hle
  exact hle.trans (le_dmp ν hi)

/-- Direct image of a configuration. Every finite subset of the image
can be lifted into the configuration before taking a witness. -/
def project (π : S →* H) (B : Set H) (x : hull (π ⁻¹' B)) : hull B := by
  classical
  refine ⟨(π '' {s : S | x.val s = true}).boolIndicator, ?_⟩
  intro F hF
  have hp (i : ↥F) : ∃ s : S, x.val s = true ∧ π s = i.val :=
    ((π '' {s : S | x.val s = true}).mem_iff_boolIndicator _).mpr (hF i.val i.property)
  choose a ha he using hp
  obtain ⟨t, ht⟩ := x.property (Finset.univ.image a) (by
    intro s hs
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
    exact ha i)
  refine ⟨π t, ?_⟩
  intro i hi
  have hm : π (a ⟨i,hi⟩ * t) ∈ B :=
    ht _ (Finset.mem_image.mpr ⟨⟨i,hi⟩, Finset.mem_univ _, rfl⟩)
  rw [map_mul, he] at hm
  exact hm

omit [Countable H] in
theorem project_iff (π : S →* H) (x : hull (π ⁻¹' B)) (a : H) :
    (project π B x).val a = true ↔ ∃ s, x.val s = true ∧ π s = a :=
  ((π '' {s : S | x.val s = true}).mem_iff_boolIndicator _).symm

omit [Countable H] in
theorem measurable_project [Countable S] (π : S →* H) (B : Set H) :
    Measurable (project π B) := by
  refine Measurable.subtype_mk (f := fun x : hull (π ⁻¹' B) => (project π B x).val)
    (h := fun x => (project π B x).property) ?_
  refine Measurable.of_eval fun a => measurable_to_bool ?_
  have he : (fun x : hull (π ⁻¹' B) => (project π B x).val a) ⁻¹' {true} =
      ⋃ s : {s : S // π s = a}, {x : hull (π ⁻¹' B) | x.val s.val = true} := by
    ext x
    change (project π B x).val a = true ↔ _
    rw [project_iff, mem_iUnion]
    exact ⟨fun ⟨s, hs, ha⟩ => ⟨⟨s, ha⟩, hs⟩, fun ⟨s, hs⟩ => ⟨s.val, hs, s.property⟩⟩
  rw [he]
  refine MeasurableSet.iUnion fun s => ?_
  have hm : Measurable (fun x : hull (π ⁻¹' B) => x.val s.val) := measurable_subtype_coe.eval
  exact hm (measurableSet_singleton true)

theorem image_monotone [Countable S] (π : S →* H) (hπ : Function.Surjective π)
    (μ : ProbabilityMeasure (hull (π ⁻¹' B))) (hμ : Invariant μ)
    (t : H) (F : Finset H) :
    mass F (μ.map (project π B)) ≤ mass F (pushed (μ.map (project π B)) t) := by
  obtain ⟨s, rfl⟩ := hπ t
  let f := project π B
  let ν := μ.map f
  have hm : MeasurePreserving f (μ : Measure _) (ν : Measure _) :=
    ⟨measurable_project π B, rfl⟩
  have ht : MeasurePreserving (shift B (π s)) (ν : Measure _) (pushed ν (π s)) :=
    ⟨(continuous_shift B _).measurable, rfl⟩
  have hF := (clopen (B := B) F).isClosed.measurableSet
  change (ν : Measure _).real (cyl B F) ≤ (pushed ν (π s) : Measure _).real (cyl B F)
  rw [← (hm.comp (hμ s)).measureReal_preimage hF.nullMeasurableSet, ← (ht.comp hm).measureReal_preimage hF.nullMeasurableSet]
  refine measureReal_mono ?_
  intro x hx a ha
  have hx' := hx a ha
  obtain ⟨z, hz, he⟩ := (project_iff π (shift _ s x) a).mp hx'
  exact (project_iff π x (a * π s)).mpr ⟨z*s, hz, by rw [map_mul, he]⟩

end QuotientLaw

open QuotientLaw

variable [Countable S] [Countable H]

theorem dmp_preimage_ge (π : S →* H) (hπ : Function.Surjective π) (B : Set H) :
    dmp B ≤ dmp (π ⁻¹' B) := by
  classical
  obtain ⟨μ, hi, hm, _⟩ := attaining B
  rw [← hm]
  refine name_bound (μ : Measure _) (fun s => shift B (π s)) (A := hit B)
    ?_ ?_ ?_ ?_ ?_
  · intro x
    rw [map_one, shift_one]
  · intro s t x
    rw [map_mul, shift_mul]
  · exact fun s => hi (π s)
  · exact (hit_clopen B).isClosed.measurableSet
  intro x F hF
  obtain ⟨u, hu⟩ := x.property (F.image π) (by
    intro a ha
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ha
    have he := hF s hs
    change x.val (1 * π s) = true at he
    rwa [one_mul] at he)
  obtain ⟨v, rfl⟩ := hπ u
  refine ⟨v, fun s hs => ?_⟩
  rw [mem_preimage, map_mul]
  exact hu _ (Finset.mem_image_of_mem _ hs)

/-- Equality under surjective maps with a right-reversible target. -/
theorem dmp_preimage_eq (π : S →* H) (hπ : Function.Surjective π)
    (hH : RightReversible H) (B : Set H) : dmp (π ⁻¹' B) = dmp B := by
  obtain ⟨μ, hi, hm, _⟩ := attaining (π ⁻¹' B)
  refine le_antisymm ?_ (dmp_preimage_ge π hπ B)
  rw [← hm]
  refine le_trans ?_ (invariant_above hH (μ.map (project π B)) (image_monotone π hπ μ hi))
  have hp : MeasurePreserving (project π B) (μ : Measure _) (μ.map (project π B)) :=
    ⟨measurable_project π B, rfl⟩
  rw [← hp.measureReal_preimage (hit_clopen B).isClosed.measurableSet.nullMeasurableSet]
  exact measureReal_mono fun x hx => (project_iff π x 1).mpr ⟨1, hx, map_one π⟩

theorem dmp_group_quotient {G : Type*} [Group G] [Countable G]
    (π : S →* G) (hπ : Function.Surjective π) (B : Set G) : dmp (π ⁻¹' B) = dmp B :=
  dmp_preimage_eq π hπ (fun a b => ⟨a⁻¹, b⁻¹, by simp⟩) B

open Amenable

omit [Countable H] in
theorem rightReversible_of_leftMean [TopologicalSpace H] [DiscreteTopology H]
    (ha : Nonempty (LeftMean H)) : RightReversible H := by
  obtain ⟨m⟩ := ha
  intro a b
  let A := Set.range (a * ·)
  have h1 : tr a (ind A) = 1 := by
    ext x
    have h : a * x ∈ A := mem_range_self x
    simp [tr_apply, ind_apply, h]
  by_contra h
  have h0 : tr b (ind A) = 0 := by
    ext y
    have h' : b * y ∉ A := fun ⟨x, hx⟩ => h ⟨x, y, hx⟩
    simp [tr_apply, ind_apply, h']
  have hab := (m.left a (ind A)).trans (m.left b (ind A)).symm
  rw [h1, h0, map_zero, m.normed] at hab
  exact one_ne_zero hab

theorem dmp_amenable_quotient [TopologicalSpace H] [DiscreteTopology H]
    (π : S →* H) (hπ : Function.Surjective π) (ha : Nonempty (LeftMean H)) (B : Set H) :
    dmp (π ⁻¹' B) = dmp B :=
  dmp_preimage_eq π hπ (rightReversible_of_leftMean ha) B

end Szemeredi
