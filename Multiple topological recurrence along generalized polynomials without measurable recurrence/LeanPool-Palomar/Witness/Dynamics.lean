module
public import Witness.Strong
public import Mathlib.MeasureTheory.Group.Prod

/-! From one measurable invertible map to the integer action.
The direction is pullback by the positive iterate, not the inverse. -/
@[expose] public section
noncomputable section
namespace Witness
open MeasureTheory Mixing Filter
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

abbrev Dyn (X : Type*) [MeasurableSpace X] := Mixing.System ZZ X

def ofMap (μ : Measure X) [IsProbabilityMeasure μ] (f : X ≃ᵐ X)
    (hf : MeasurePreserving f μ μ) : Dyn X where
  measure := μ
  probability := inferInstance
  act g := (f.toEquiv ^ g.toAdd : Equiv.Perm X)
  act_one := by
    change ⇑(f.toEquiv ^ (0 : ℤ) : Equiv.Perm X) = _
    rw [zpow_zero]
    rfl
  act_mul g h := by
    change ⇑(f.toEquiv ^ (g.toAdd + h.toAdd) : Equiv.Perm X) = _
    rw [zpow_add]
    rfl
  preserves g := by
    cases g.toAdd with
    | ofNat n =>
      rw [Int.ofNat_eq_natCast,zpow_natCast,Equiv.Perm.coe_pow]
      exact hf.iterate n
    | negSucc n =>
      rw [zpow_negSucc,← inv_pow,Equiv.Perm.coe_pow]
      exact (hf.symm f).iterate _

theorem ofMap_step (μ : Measure X) [IsProbabilityMeasure μ] (f : X ≃ᵐ X)
    (hf : MeasurePreserving f μ μ) : (ofMap μ f hf).act step = f := by
  change ⇑(f.toEquiv ^ (1 : ℤ) : Equiv.Perm X) = _
  rw [zpow_one]
  rfl

def advance (T : Dyn X) (n : ℕ) := T.act (atTime n)

theorem advance_zero (T : Dyn X) : advance T 0 = id := T.act_one

theorem advance_add (T : Dyn X) (n m : ℕ) (x : X) :
    advance T (n+m) x = advance T n (advance T m x) := by
  simp only [advance,atTime_add,T.act_mul,Function.comp_apply]

theorem advance_succ (T : Dyn X) (n : ℕ) (x : X) :
    advance T (n+1) x = T.act step (advance T n x) := by
  rw [Nat.add_comm,advance_add]
  rfl

theorem undo (T : Dyn X) (g : ZZ) (x : X) : T.act g⁻¹ (T.act g x) = x := by
  change (T.act g⁻¹ ∘ T.act g) x = _
  rw [← T.act_mul,inv_mul_cancel,T.act_one]
  rfl

def skewMap [AddCommGroup Y] [MeasurableAdd₂ Y] [MeasurableNeg Y]
    (T : Dyn X) (c : X → Y) (hc : Measurable c) : X × Y ≃ᵐ X × Y where
  toFun p := (T.act step p.1, c p.1 + p.2)
  invFun p := (T.act step⁻¹ p.1, -c (T.act step⁻¹ p.1) + p.2)
  left_inv p := by simp [undo]
  right_inv p := by
    have h := undo T step⁻¹ p.1
    rw [inv_inv] at h
    simp [h]
  measurable_toFun := ((T.preserves step).measurable.comp measurable_fst).prodMk
    ((hc.comp measurable_fst).add measurable_snd)
  measurable_invFun := by
    have h : Measurable (fun p : X × Y => T.act step⁻¹ p.1) :=
      (T.preserves step⁻¹).measurable.comp measurable_fst
    exact h.prodMk ((hc.comp h).neg.add measurable_snd)

variable [AddCommGroup Y] [MeasurableAdd₂ Y] [MeasurableNeg Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] [ν.IsAddLeftInvariant]

theorem skew_measure (T : Dyn X) {c : X → Y} (hc : Measurable c) :
    MeasurePreserving (skewMap T c hc) (T.measure.prod ν) (T.measure.prod ν) :=
  (T.preserves step).skew_product (g := fun x y => c x + y)
    ((hc.comp measurable_fst).add measurable_snd)
    (.of_forall fun x => (measurePreserving_add_left ν (c x)).map_eq)

def skew (T : Dyn X) {c : X → Y} (hc : Measurable c) : Dyn (X × Y) :=
  ofMap _ _ (skew_measure ν T hc)

theorem skew_step (T : Dyn X) {c : X → Y} (hc : Measurable c) (p : X × Y) :
    (skew ν T hc).act step p = (T.act step p.1,c p.1 + p.2) := by
  rw [skew,ofMap_step]
  rfl

structure Avoids (T : Dyn X) (S : Set ℕ) (η : ℝ) (A : Set X) : Prop where
  measurable : MeasurableSet A
  large : 1/2 - η < T.measure.real A
  empty : ∀ n ∈ S, A ∩ advance T n ⁻¹' A = ∅

end Witness
