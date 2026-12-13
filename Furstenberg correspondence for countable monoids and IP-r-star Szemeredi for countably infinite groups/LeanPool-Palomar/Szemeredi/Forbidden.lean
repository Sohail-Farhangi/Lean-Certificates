module

public import Szemeredi.Correspondence
public import Mathlib.Tactic.Linarith

/-! # Forbidden pairs in monoids and the effect of a right collapse -/
@[expose] public section
noncomputable section
open Set MeasureTheory
namespace Szemeredi
variable {S : Type*} [Monoid S] {B : Set S}

theorem forbidden_disjoint {x y : S} (hB : ∀ t, x*t ∈ B → y*t ∉ B) :
    Disjoint {C : hull B | C.val x = true} {C : hull B | C.val y = true} := by
  classical
  apply Set.disjoint_left.mpr
  intro C hx hy
  obtain ⟨t,ht⟩ := C.property {x,y} (by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact hx
    · exact hy)
  exact hB t (ht x (by simp)) (ht y (by simp))

theorem measurable_coord (B : Set S) (x : S) :
    MeasurableSet {C : hull B | C.val x = true} :=
  (measurableSet_singleton true).preimage
    ((measurable_pi_apply x).comp measurable_subtype_coe)

variable [Countable S]

/-- A pair excluded on every right translate leaves room for at most one half density. -/
theorem forbidden_half {x y : S} (hB : ∀ t, x*t ∈ B → y*t ∉ B) : dmp B ≤ 1/2 := by
  obtain ⟨ν,hi,hm,_⟩ := attaining B
  have hle : (ν : Measure (hull B)).real
    ({C : hull B | C.val x = true} ∪ {C : hull B | C.val y = true}) ≤ 1 :=
    measureReal_le_one
  rw [measureReal_union (forbidden_disjoint hB) (measurable_coord B y),
    marginal hi x,marginal hi y,hm] at hle
  linarith

/-- If a pair is identified by one right multiplier and excluded after another,
its common coordinate marginal must vanish. -/
theorem forbidden_collapse {x y c d : S} (hc : x*c = y*c)
    (hB : ∀ t, x*d*t ∈ B → y*d*t ∉ B) : dmp B = 0 := by
  obtain ⟨ν,hi,hm,_⟩ := attaining B
  let E := {C : hull B | C.val x = true} ∩ {C : hull B | C.val y = true}
  have he : MeasurableSet E := (measurable_coord B x).inter (measurable_coord B y)
  have hd : shift B d ⁻¹' E = ∅ := disjoint_iff_inter_eq_empty.mp (forbidden_disjoint hB)
  have h' : shift B c ⁻¹' E = {C : hull B | C.val (y*c) = true} := by
    ext C
    change (C.val (x*c) = true ∧ C.val (y*c) = true) ↔ _
    rw [hc,and_self]
    rfl
  have h := ((hi c).measureReal_preimage he.nullMeasurableSet).trans
    ((hi d).measureReal_preimage he.nullMeasurableSet).symm
  rw [h',hd,marginal hi (y*c),hm,measureReal_empty] at h
  exact h

theorem forbidden_zero {a c d : S} (hc : a*c = c)
    (hB : ∀ t, d*t ∈ B → (a*d)*t ∉ B) : dmp B = 0 :=
  forbidden_collapse (x := 1) (y := a) (c := c) (d := d) (by rw [one_mul,hc])
    (by rw [one_mul]; exact hB)

end Szemeredi
