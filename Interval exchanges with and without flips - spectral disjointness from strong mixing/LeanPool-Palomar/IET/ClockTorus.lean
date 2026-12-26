module

public import IET.ClockAtomless
public import IET.ClockCoordinates
public import IET.BoundaryRational
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Monomial coordinates on the full phase torus

The evaluation map used in the polynomial uniqueness argument is
precisely evaluation of a character after this change of coordinates.
-/

@[expose] public section
noncomputable section

namespace IET.Clock

open Filter MeasureTheory Mixing IET.Boundary IET.Hierarchy
open scoped Topology

variable {Δ : Type*} [AddCommGroup Δ] {k : ℕ} (e : Δ ≃+ (Fin k → ℤ))

def generator (i : Fin k) : Δ := e.symm (Pi.single i 1)

theorem generator_ne_zero (i : Fin k) : generator e i ≠ 0 := by
  intro he
  have h := congrArg (fun x => e x i) he
  simp [generator] at h

theorem expansion (x : Δ) : ∑ i, (e x i) • generator e i = x := by
  apply e.injective
  rw [map_sum]
  ext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · simp [generator]
  · intro i _ hi
    simp [generator,Pi.single_eq_of_ne (Ne.symm hi)]
  · simp

def character (z : Fin k → Circle) : Phase Δ := by
  let _ : TopologicalSpace (Multiplicative Δ) := ⊥
  let _ : DiscreteTopology (Multiplicative Δ) := ⟨rfl⟩
  let p : Multiplicative Δ →* Circle :=
    { toFun a := ∏ i, (z i) ^ (e a.toAdd i)
      map_one' := by simp
      map_mul' a b := by simp only [toAdd_mul,map_add,Pi.add_apply,zpow_add,Finset.prod_mul_distrib] }
  exact ⟨p,continuous_of_discreteTopology⟩

theorem wave_character (z : Fin k → Circle) (x : Δ) :
    wave x (character e z) = ∏ i, (z i : ℂ) ^ (e x i) :=
  map_prod Circle.coeHom (fun i => (z i) ^ (e x i)) Finset.univ

theorem monomial_character (z : Fin k → Circle) (a : Fin k → ℤ) :
    evalMonomial z (.ofAdd a) = wave (e.symm a) (character e z) := by
  rw [wave_character,e.apply_symm_apply]
  rfl

theorem character_continuous : Continuous (character e) := by
  let _ : TopologicalSpace (Multiplicative Δ) := ⊥
  let _ : DiscreteTopology (Multiplicative Δ) := ⟨rfl⟩
  change Continuous (fun z => (character e z : Multiplicative Δ →ₜ* Circle))
  apply ContinuousMonoidHom.continuous_of_continuous_uncurry
  rw [continuous_iff_continuousAt]
  rintro ⟨z,g⟩
  have hg : ∀ᶠ p : (Fin k → Circle) × Multiplicative Δ in 𝓝 (z,g), p.2 = g := by
    have hv : ∀ᶠ t in 𝓝 g, t = g := (isOpen_discrete _).mem_nhds (Set.mem_singleton g)
    exact (continuous_snd.tendsto (z,g)).eventually hv
  have hc : Continuous (fun z : Fin k → Circle => ∏ i, z i ^ (e g.toAdd i)) := by fun_prop
  apply ((hc.comp continuous_fst).tendsto (z,g)).congr'
  filter_upwards [hg] with p hp
  change (∏ i, p.1 i ^ (e g.toAdd i)) = ∏ i, p.1 i ^ (e p.2.toAdd i)
  rw [hp]

def coords (χ : Phase Δ) (i : Fin k) : Circle :=
  dualEvaluation (Multiplicative.ofAdd (generator e i)) χ

theorem coords_character (z : Fin k → Circle) : coords e (character e z) = z := by
  funext i
  apply Subtype.ext
  change wave (generator e i) (character e z) = (z i : ℂ)
  rw [wave_character, Finset.prod_eq_single i]
  · simp [generator]
  · intro j _ hj
    simp [generator,Pi.single_eq_of_ne hj]
  · simp

theorem character_coords (χ : Phase Δ) : character e (coords e χ) = χ := by
  apply phase_ext
  intro x
  rw [wave_character]
  have hsum (s : Finset (Fin k)) :
      (∏ i ∈ s, (coords e χ i : ℂ) ^ e x i) =
        wave (∑ i ∈ s, (e x i) • generator e i) χ := by
    induction s using Finset.induction_on with
    | empty => simp [wave_zero]
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi,Finset.sum_insert hi,wave_add,wave_zsmul,ih]
      rfl
  rw [hsum,expansion]

variable [MeasurableSpace Circle] [BorelSpace Circle]

theorem coords_measurable : Measurable (coords e) :=
  Measurable.of_eval fun i => (dualEvaluation (Multiplicative.ofAdd (generator e i))).continuous.measurable

def factors (μ : Measure (Phase Δ)) (i : Fin k) : Measure Circle :=
  coordinateLaw μ (generator e i)

instance factors_probability (μ : Measure (Phase Δ)) [IsProbabilityMeasure μ] (i : Fin k) :
    IsProbabilityMeasure (factors e μ i) := by unfold factors; infer_instance

theorem coordinate_product_moment (μ : Measure (Phase Δ)) [IsProbabilityMeasure μ] (x : Δ) :
    (∫ χ, wave x χ ∂(Measure.pi (factors e μ)).map (character e)) =
      ∏ i, ∫ χ, wave (e x i • generator e i) χ ∂μ := by
  rw [integral_map (character_continuous e).measurable.aemeasurable
    (wave x).continuous.aestronglyMeasurable]
  simp only [wave_character]
  rw [integral_fintype_prod_eq_prod (fun i (z : Circle) => (z : ℂ) ^ e x i)]
  exact Finset.prod_congr rfl (fun i _ => coordinate_moment _ _ _)

end IET.Clock

end
