module
public import Revision.EHCost
public import Revision.EHNames

/-! Information in one block conditioned on its successor, including either empty block. -/
@[expose] public section
noncomputable section
namespace Katznelson.TailBound
open Finset
open Set Filter Topology Function MeasureTheory
open scoped ENNReal


open Lifting
variable {Z : Process} {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {f : Z.Y → A}

omit [Nonempty A] in
theorem stationary (hf : Measurable f) (t : ℤ) :
    observableEntropy Z.μ (f ∘ Z.R t) = observableEntropy Z.μ f := by
  have he (a : A) : Z.μ.real ((f ∘ Z.R t) ⁻¹' {a}) = Z.μ.real (f ⁻¹' {a}) :=
    (Z.mp t).measureReal_preimage (hf (measurableSet_singleton _)).nullMeasurableSet
  simp only [observableEntropy,he]

omit [Nonempty A] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem cut_iff {x y : Z.Y} (n m : ℕ) :
    name Z f (n+m) x = name Z f (n+m) y ↔
    name Z f m (Z.R n x) = name Z f m (Z.R n y) ∧ name Z f n x = name Z f n y := by
  simp only [name_iff,← Z.add]
  constructor
  · intro h
    refine ⟨fun i hi => ?_,fun i hi => h i (by omega)⟩
    simpa only [Nat.cast_add] using h (i+n) (by omega)
  intro h i hi
  by_cases hm : i < n
  · exact h.2 i hm
  have hh := h.1 (i-n) (by omega)
  rwa [show ((i-n:ℕ):ℤ)+(n:ℤ) = i by omega] at hh

theorem gap_eq (hf : Measurable f) (n m : ℕ) :
    info Z f (n+m) - info Z f m = cost Z.μ (name Z f n) (name Z f m ∘ Z.R n) := by
  unfold cost
  rw [stationary (name_meas hf m)]
  congr 1
  apply entropy_eq Z.μ (name_meas hf (n+m))
    (((name_meas hf m).comp (Z.mp n).measurable).prodMk (name_meas hf n))
  intro x y
  simp only [Prod.mk.injEq,Function.comp_apply,cut_iff n m]

omit [Nonempty A] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem longer {n m : ℕ} (h : n ≤ m) (t : ℤ) :
    Determines (name Z f m ∘ Z.R t) (name Z f n ∘ Z.R t) := by
  intro x y hx
  exact name_iff.mpr fun i hi => name_iff.mp hx i (hi.trans_le h)

end Katznelson.TailBound
end
