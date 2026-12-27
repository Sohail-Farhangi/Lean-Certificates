module
public import Szemeredi.ArrayLocality
public import Szemeredi.ArrayExpand

/-! # Binary observations and ordered subdiagrams -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace
open scoped Classical

namespace Szemeredi.Seeds.Array

variable {d n : ℕ} {B : Set ℕ} {x : Cell d} {Ω : Type*} {A : Bits d Ω}

abbrev Code (d : ℕ) := Addr d → Bool

def mask (A : Bits d Ω) (S : Set (Addr d)) (w : Ω) : Code d :=
  fun t => decide (t ∈ S ∧ w ∈ A t)

theorem mask_bit (A : Bits d Ω) (S : Set (Addr d)) {a : Addr d} (ha : a ∈ S) :
    (fun w => mask A S w a) ⁻¹' {true} = A a := by
  ext w
  simp [mask,ha]

theorem observed_mask (A : Bits d Ω) (S : Set (Addr d)) :
    observed (mask A S) = field A S := by
  apply le_antisymm
  · let _ := field A S
    apply measurable_iff_comap_le.mp
    apply Measurable.of_eval
    intro a
    apply measurable_to_bool
    by_cases ha : a ∈ S
    · rw [mask_bit A S ha]
      exact bit_meas A ha
    have h : (fun w => mask A S w a) ⁻¹' {true} = ∅ := by ext; simp [mask,ha]
    rw [h]
    exact MeasurableSet.empty
  · apply generateFrom_le
    rintro _ ⟨a,ha,rfl⟩
    exact ⟨(fun z : Code d => z a) ⁻¹' {true},
      measurable_pi_apply a (measurableSet_singleton _), mask_bit A S ha⟩

variable (A : Bits d Ω) (B : Set ℕ) (x : Cell d) (D : Fin n → Finset (Fin d))

/-- A field at each node, with components off its scope padded by zeros. -/
def encode (w : Ω) (i : Fin n) : Code d := mask A (block B x (D i)) w

theorem fields_encode (i : Fin n) :
    Diagram.fields (encode A B x D) i = scope A B x (D i) :=
  observed_mask A (block B x (D i))

theorem measurable_encode [MeasurableSpace Ω] (hA : ∀ a, MeasurableSet (A a)) :
    Measurable (encode A B x D) := by
  apply Measurable.of_eval
  intro i
  apply measurable_iff_comap_le.mpr
  exact (fields_encode A B x D i).le.trans (field_le hA _)

/-- A list of types, closed under deletions and in a linear extension of inclusion. -/
structure Schedule (D : Fin n → Finset (Fin d)) : Prop where
  sorted : ∀ i j : Fin n, j.val < i.val → ∃ t ∈ D i, t ∉ D j
  complete : ∀ i, ∀ t ∈ D i, ∃ j : Fin n, j.val < i.val ∧ D j = (D i).erase t

def parents (i : Fin n) : Set (Fin n) :=
  {j | j.val < i.val ∧ ∃ t ∈ D i, D j = (D i).erase t}

theorem parents_order : ∀ i, ∀ j ∈ parents D i, j.val < i.val := fun _ _ h => h.1

theorem lower_encode (hD : Schedule D) (i : Fin n) :
    Diagram.lower (parents D) (encode A B x D) i = strict A B x (D i) := by
  apply le_antisymm
  · refine iSup_le fun j => ?_
    obtain ⟨t,ht,he⟩ := j.prop.2
    rw [fields_encode,he]
    exact le_iSup (fun r : D i => scope A B x ((D i).erase r.val)) ⟨t,ht⟩
  · refine iSup_le fun t => ?_
    obtain ⟨j,hj,he⟩ := hD.complete i _ t.prop
    refine le_iSup_of_le (⟨j,hj,t.val,t.prop,he⟩ : parents D i) ?_
    rw [fields_encode]
    exact (congrArg (scope A B x) he).ge

end Szemeredi.Seeds.Array
