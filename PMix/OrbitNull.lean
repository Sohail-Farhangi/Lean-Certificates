module

public import PMix.OrbitCopies

/-! # Measurable graphs cannot carry mass on infinite stabilizer orbits -/
@[expose] public section
noncomputable section
namespace PMix.Sectors
open Set MeasureTheory Function
open scoped Function
open scoped Classical ENNReal
variable {X Γ : Type*} [MeasurableSpace X] [MeasurableEq X] {g : Γ → X → X}
    {ν : Measure (X × X)} {f : X → X} {N : ℕ}


variable [IsFiniteMeasure ν] [Countable Γ] [Nonempty Γ]

theorem many_copies (hg : ∀ a, Measurable (g a)) (hf : Measurable f)
    (hp : ∀ a, MeasurePreserving (Prod.map (g a) (g a)) ν ν) (N : ℕ) :
    N * ν.real (above {x | Mobile g x (f x)} f) ≤ ν.real univ := by
  obtain ⟨i,hi⟩ := exists_surjective_nat (Fin N → Γ)
  let A (n : ℕ) := choiceSet g f (i n)
  let S := disjointed A
  have hs : ∀ n, MeasurableSet (S n) :=
    MeasurableSet.disjointed (f := A) fun n ↦ choice_meas hg hf _
  have hd := disjoint_disjointed A
  have he : {x | Mobile g x (f x)} ⊆ ⋃ n, S n := by
    unfold S
    rw [iUnion_disjointed]
    intro x hx
    obtain ⟨a,ha⟩ := hx N
    obtain ⟨n,rfl⟩ := hi a
    exact mem_iUnion.mpr ⟨n,ha⟩
  let E := above {x | Mobile g x (f x)} f
  have hc (j : Fin N) : ν.real E ≤ ν.real (copy i g f S j) := by
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    refine le_trans (measure_mono ?_) (le_copy hg hf hp hs hd (disjointed_subset A) j)
    exact fun _ h ↦ ⟨he h.1,h.2⟩
  calc
    _ = ∑ _j : Fin N, ν.real E := by simp [E]
    _ ≤ ∑ j : Fin N, ν.real (copy i g f S j) := Finset.sum_le_sum fun j _ ↦ hc j
    _ = ν.real (⋃ j, copy i g f S j) :=
      (measureReal_iUnion_fintype (copy_disjoint hd (disjointed_subset A))
        (copy_meas hg hf hs)).symm
    _ ≤ _ := measureReal_mono (subset_univ _)

theorem mobile_null (hg : ∀ a, Measurable (g a)) (hf : Measurable f)
    (hp : ∀ a, MeasurePreserving (Prod.map (g a) (g a)) ν ν) :
    ν (above {x | Mobile g x (f x)} f) = 0 := by
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  by_contra h
  obtain ⟨N,hN⟩ := exists_nat_gt (ν.real univ / ν.real (above {x | Mobile g x (f x)} f))
  exact (not_lt_of_ge (many_copies hg hf hp N)) ((div_lt_iff₀
    (lt_of_le_of_ne measureReal_nonneg (Ne.symm h))).mp hN)

end PMix.Sectors
