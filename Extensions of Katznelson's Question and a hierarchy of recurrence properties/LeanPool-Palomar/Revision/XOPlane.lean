module
public import Revision.AAction

/-! §21.2. From two commuting invertible probability-preserving transformations to the action used in the proof. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

variable {X : Type} [MeasurableSpace X] {μ : Measure X}

theorem preserved_powers (T : X ≃ᵐ X) (h : MeasurePreserving T μ μ) (n : ℤ) :
    MeasurePreserving ((T.toEquiv : Equiv.Perm X)^n) μ μ := by
  cases n with
  | ofNat i =>
    rw [Int.ofNat_eq_natCast,zpow_natCast,Equiv.Perm.coe_pow]
    exact h.iterate _
  | negSucc i =>
    rw [show Int.negSucc i = -((i+1:ℕ):ℤ) by omega,zpow_neg,zpow_natCast,← inv_pow,
      Equiv.Perm.coe_pow]
    exact (MeasurePreserving.symm T h).iterate _

variable [IsProbabilityMeasure μ] (D B : X ≃ᵐ X)
  (hd : MeasurePreserving D μ μ) (hb : MeasurePreserving B μ μ) (h : Function.Commute D B)

/-- This construction imposes no individual ergodicity condition. -/
def Plane.of_pair : Plane where
  X := X
  m := inferInstance
  μ := μ
  prob := inferInstance
  S j := ((D.toEquiv : Equiv.Perm X)^j.1 * (B.toEquiv : Equiv.Perm X)^j.2 : Equiv.Perm X)
  zero x := by simp
  add i j x := by
    have hc : Commute (D.toEquiv : Equiv.Perm X) (B.toEquiv : Equiv.Perm X) := Equiv.Perm.ext h
    rw [Prod.fst_add, Prod.snd_add,zpow_add,zpow_add, mul_assoc,
      (hc.zpow_zpow j.1 i.2).left_comm, ← mul_assoc, Equiv.Perm.mul_apply]
  mp j := (preserved_powers D hd j.1).comp (preserved_powers B hb j.2)

theorem Plane.of_pair_axes (x : X) :
    (Plane.of_pair D B hd hb h).S (1,0) x = D x ∧
    (Plane.of_pair D B hd hb h).S (b 1) x = B x := by
  simp [Plane.of_pair,b]

end Katznelson.Lifting.Averaging
end
