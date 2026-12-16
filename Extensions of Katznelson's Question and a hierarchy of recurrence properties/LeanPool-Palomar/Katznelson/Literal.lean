module
public import Katznelson.Generator
public import Katznelson.TheoremA
public import Katznelson.TheoremB

/-! Direct restatements of the main theorems in terms of homeomorphisms, inverse images, and Mathlib measure predicates. -/
@[expose] public section
noncomputable section
namespace Katznelson.Paper
open Set MeasureTheory TopologicalSpace Filter Topology


variable {X : Type} [TopologicalSpace X]

def missed (T : X ≃ₜ X) (R : Set ℕ) (U : Set X) : Prop :=
  ∀ r ∈ R, U ∩ (T : X → X)^[r] ⁻¹' U = ∅

theorem omitted {T : X ≃ₜ X} {R : Set ℕ} {U : Set X} (hr : 0 ∉ R) :
    ¬ (action T).Returns R U ↔ missed T R U := by
  rw [returns_iff]
  constructor
  · intro h r hmem
    exact Set.not_nonempty_iff_eq_empty.mp
      (fun hn => h ⟨r,hmem,Nat.pos_of_ne_zero (fun e => hr (e ▸ hmem)),hn⟩)
  · rintro h ⟨r,hmem,_,hne⟩
    exact hne.ne_empty (h r hmem)

abbrev shift (Y : Binary) := Y.act.homeo 1

theorem dense_orbits (Y : Binary) (x : Y.states) :
    Dense (Set.range (fun n : ℤ => (shift Y ^ n) x)) :=
  (minimal_iff (shift Y)).mp (by rw [shift, recover]; exact Y.minimal) x

theorem misses {R : Set ℕ} (hr : 0 ∉ R) {Y : Binary} (h : Y.Avoids R) :
    missed (shift Y) R Y.one := by
  apply (omitted hr).mp
  rw [shift, recover]
  exact h.2

theorem covers {Y : Binary} (h : Y.Four) :
    (⋃ i : Fin 4, (shift Y : Y.states → Y.states)^[i.val] ⁻¹' Y.one) = univ := by
  refine eq_univ_iff_forall.mpr fun x => ?_
  obtain ⟨i,hi⟩ := h x
  apply Set.mem_iUnion.mpr
  refine ⟨i, ?_⟩
  rw [Set.mem_preimage, ← at_nat,shift,recover]
  exact hi

theorem unique {Y : Binary} (h : Y.Strict) :
    ∃! μ : ProbabilityMeasure Y.states, MeasurePreserving (shift Y) (μ : Measure Y.states) μ := by
  have he (μ : ProbabilityMeasure Y.states) :
      MeasurePreserving (shift Y) (μ : Measure Y.states) μ ↔ Y.act.InvariantLaw μ := by
    rw [← invariant_iff,shift,recover]
  simp_rw [he]
  exact h

/-- Theorem A with inverse iterates of one homeomorphism and Mathlib invariance. -/
theorem four_translates :
    ∃ (R : Set ℕ) (Y : Binary), 0 ∉ R ∧ (∀ r ∈ R, 4 ∣ r) ∧ Bohr R ∧
      (∀ x, Dense (Set.range (fun n : ℤ => (shift Y ^ n) x))) ∧
      (∃! μ : ProbabilityMeasure Y.states,
        MeasurePreserving (shift Y) (μ : Measure Y.states) μ) ∧
      Y.one.Nonempty ∧
      (⋃ i : Fin 4, (shift Y : Y.states → Y.states)^[i.val] ⁻¹' Y.one) = univ ∧
      missed (shift Y) R Y.one := by
  obtain ⟨R,Y,h0,hd,hb,hu,hf,ha⟩ := bohr_corollary
  exact ⟨R,Y,h0,hd,hb,dense_orbits Y,unique hu,ha.1,covers hf,misses h0 ha⟩


/-- Theorem B. Only an injection is required in the universal conclusion.
The constructed subshift has a homeomorphism for the weak topology. -/
theorem prescription (P : Set Profile) (hne : P.Nonempty) (hc : IsClosed P) :
    ∃ R : Set ℕ, 0 ∉ R ∧
      (∀ {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [MetrizableSpace Z]
        [Nonempty Z] [MeasurableSpace Z] [BorelSpace Z] (T : Z ≃ₜ Z),
        (∀ x, Dense (Set.range (fun n : ℤ => (T ^ n) x))) →
        (∃ U, IsOpen U ∧ Set.Nonempty U ∧ missed T R U) →
          Nonempty (P ↪ ergodics T)) ∧
      ∃ Y : Binary, (∀ x, Dense (Set.range (fun n : ℤ => (shift Y ^ n) x))) ∧
        Nonempty (P ≃ₜ ergodics (shift Y)) ∧ Y.one.Nonempty ∧ missed (shift Y) R Y.one := by
  obtain ⟨R,h0,hb,Y,ha,hy⟩ := theoremB P hne hc
  refine ⟨R,h0,?_,Y,dense_orbits Y,?_,ha.1,misses h0 ha⟩
  · intro Z _ _ _ _ _ _ T hm h
    rw [← boundary_eq]
    obtain ⟨U,ho,hn,hu⟩ := h
    exact hb (action T) ((minimal_iff T).mpr hm)
      (fun ht => (omitted h0).mpr hu (ht U ho hn))
  · rw [identifies] at hy
    exact hy

end Katznelson.Paper
end
