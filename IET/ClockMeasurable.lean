module

public import IET.ClockCompact
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-!
# Measurability of the clock data and limiting laws

The letter group is fixed. Subgroup-dependent choices may be made once
per triple of subgroups; every measurable structure on the output is
allowed since only countably many triples can occur. The unsplit law
on the letter torus is measurable by its scalar Fourier moments.
-/

@[expose] public section
noncomputable section

namespace IET.Clock

open Filter MeasureTheory Mixing IET.Boundary
open scoped Topology

variable {G X Y : Type*} [AddCommGroup G] [MeasurableSpace X] [MeasurableSpace Y]

theorem countable_subgroups [Countable G] [Module.Finite ℤ G] :
    Countable (AddSubgroup G) := by
  let f (s : Finset G) := Submodule.span ℤ (s : Set G)
  have hs : Function.Surjective f := fun M => IsNoetherian.noetherian M
  let _ := hs.countable
  exact (AddSubgroup.toIntSubmodule (M := G)).injective.countable

variable (h : X → ℕ → G →+ ℤ) (r : X → G →+ ℝ)

theorem measurable_eventual (hm : ∀ n a, Measurable fun x => h x n a)
    (a : G) (z : ℤ) : Measurable (fun x => ∀ᶠ n in atTop, h x n a = z) := by
  simp only [eventually_atTop]
  apply Measurable.exists
  intro N
  apply Measurable.forall
  intro n
  exact measurable_const.imp ((hm n a).eq_const z)

theorem measurable_stable (hm : ∀ n a, Measurable fun x => h x n a)
    (a : G) : Measurable (fun x => a ∈ stable (h x)) :=
  Measurable.exists (p := fun z x => ∀ᶠ n in atTop, h x n a = z)
    (measurable_eventual h hm a)

theorem measurable_subgroup_test [Countable G] (L : X → AddSubgroup G)
    (hL : ∀ a, Measurable fun x => a ∈ L x) (S : AddSubgroup G) :
    Measurable (fun x => L x = S) := by
  have he : (fun x => L x = S) = (fun x => ∀ a, a ∈ L x ↔ a ∈ S) :=
    funext fun _ => propext ⟨fun h a => by rw [h],AddSubgroup.ext⟩
  rw [he]
  exact Measurable.forall (fun a => (hL a).iff measurable_const)

/-- For charts given only by their limit data, choices depending on the
three subgroups are still measurable. -/
theorem measurable_marks_choices [Countable G] [Module.Finite ℤ G]
    (b : X → ℕ → G →+ ℤ) (r : X → G →+ ℝ)
    (hm : ∀ a z, Measurable fun x => ∀ᶠ n in atTop, b x n a = z)
    (hr : ∀ a, Measurable fun x => r x a)
    (choose : AddSubgroup G → AddSubgroup G → AddSubgroup G → Y) :
    Measurable (fun x => choose (exactRel (b x)) (stable (b x)) (r x).ker) := by
  let _ : Countable (AddSubgroup G) := countable_subgroups
  intro E _
  have he : (fun x => choose (exactRel (b x)) (stable (b x)) (r x).ker) ⁻¹' E =
      {x | ∃ A B C, exactRel (b x) = A ∧ stable (b x) = B ∧
        (r x).ker = C ∧ choose A B C ∈ E} := by
    ext x
    exact ⟨fun hx => ⟨_,_,_,rfl,rfl,rfl,hx⟩,by rintro ⟨_,_,_,rfl,rfl,rfl,hx⟩; exact hx⟩
  rw [he]
  apply Measurable.setOf
  apply Measurable.exists
  intro A
  apply Measurable.exists
  intro B
  apply Measurable.exists
  intro C
  exact (measurable_subgroup_test (fun x => exactRel (b x)) (fun a => hm a 0) A).and
    ((measurable_subgroup_test (fun x => stable (b x)) (fun a =>
      Measurable.exists (p := fun z x => ∀ᶠ n in atTop, b x n a = z) (hm a)) B).and
      ((measurable_subgroup_test (fun x => (r x).ker) (fun a => (hr a).eq_const 0) C).and
        measurable_const))

theorem measurable_choices [Countable G] [Module.Finite ℤ G]
    (hm : ∀ n a, Measurable fun x => h x n a) (hr : ∀ a, Measurable fun x => r x a)
    (choose : AddSubgroup G → AddSubgroup G → AddSubgroup G → Y) :
    Measurable (fun x => choose (exactRel (h x)) (stable (h x)) (r x).ker) := by
  exact measurable_marks_choices h r (measurable_eventual h hm) hr choose

/-- Fourier coordinates suffice to test measurability. In particular
one need not select a subsequence measurably in order to recover the
law from prescribed moments. -/
theorem measurable_laws [Countable G]
    (ν : X → ProbabilityMeasure (Phase G))
    (hm : ∀ a, Measurable fun x => transform (ν x) a) : Measurable ν := by
  let _ : Countable (Multiplicative G) := Multiplicative.ofAdd.surjective.countable
  suffices hv : Measurable (fun x => (ν x : Measure (Phase G))) from
    hv.subtype_mk
  let _ : MeasurableSpace (ProbabilityMeasure (Phase G)) := borel _
  let _ : BorelSpace (ProbabilityMeasure (Phase G)) := ⟨rfl⟩
  have hv : Measurable ν := by
    apply transform_closed.measurableEmbedding.measurable_comp_iff.mp
    exact Measurable.of_eval hm
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    BorelSpace.measurable_eq isPiSystem_isOpen
  intro E hE
  have hl : LowerSemicontinuous (fun μ : ProbabilityMeasure (Phase G) =>
      (μ : Measure (Phase G)) E) := by
    apply lowerSemicontinuous_iff_le_liminf.mpr
    intro μ
    exact ProbabilityMeasure.le_liminf_measure_open_of_tendsto
      (show Tendsto id (𝓝 μ) (𝓝 μ) from tendsto_id) hE
  exact hl.measurable.comp hv

theorem measurable_of_realizations [Countable G] (σ : Measure Frequency)
    (hm : ∀ n a, Measurable fun x => h x n a)
    (ν : X → ProbabilityMeasure (Phase G))
    (hv : ∀ x, HasMoments σ (h x) (AddMonoidHom.id G) (ν x : Measure (Phase G))) :
    Measurable ν := by
  apply measurable_laws
  intro a
  let c (k : ℤ) := spectralFourier σ (.ofAdd k)
  exact measurable_of_tendsto_metrizable
    (f := fun n x => c (h x n a))
    (fun n => (measurable_of_countable c).comp (hm n a)) (tendsto_pi_nhds.mpr (fun x => hv x a))

/-- In a family of charts the measurable data can be only the
pointwise limiting integer clock. The realizing sequences used to
certify that clock may be chosen independently in each chart. -/
theorem measurable_of_marks [Countable G] [MeasurableSpace (Option ℤ)]
    [MeasurableSingletonClass (Option ℤ)] {σ : Measure Frequency} (hσ : Rajchman σ)
    (d : ∀ x, Dichotomy (h x)) (φ : X → G → Option ℤ)
    (hp : ∀ a, Measurable fun x => φ x a)
    (hc : ∀ x a z, φ x a = some z ↔ ∀ᶠ n in atTop, h x n a = z)
    (ν : X → ProbabilityMeasure (Phase G))
    (hv : ∀ x, HasMoments σ (h x) (AddMonoidHom.id G) (ν x : Measure (Phase G))) :
    Measurable ν := by
  apply measurable_laws
  intro a
  let value : Option ℤ → ℂ := fun o => o.elim 0 (fun z => spectralFourier σ (.ofAdd z))
  have he : (fun x => transform (ν x) a) = value ∘ (fun x => φ x a) := by
    funext x
    dsimp only [Function.comp_apply]
    cases hφ : φ x a with
    | none =>
      exact (hv x).escaping_moment (d x) hσ a (by
        rintro ⟨z,hz⟩
        cases hφ.symm.trans ((hc x a z).mpr hz))
    | some z =>
      exact tendsto_nhds_unique (hv x a) (tendsto_const_nhds.congr'
        (((hc x a z).mp hφ).mono fun n hn => by dsimp [value]; rw [hn]))
  rw [he]
  exact (measurable_of_countable value).comp (hp a)

end IET.Clock

end
