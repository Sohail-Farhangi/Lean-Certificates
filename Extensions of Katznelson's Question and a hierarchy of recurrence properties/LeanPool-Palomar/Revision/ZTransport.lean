module
public import Revision.ZHead

/-! Conjugating the family of transformations that defines a relative finite-rank space. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.ZeroMean
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
open Matrix
variable {R : Type} [CommRing R] [Algebra ℝ R] {φ : State R} {Y : Base φ} {H : Acts R}
variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable {H' H'' : Acts R} {g k : Sym R}
def Sends (g : Sym R) (H H' : Acts R) := ∀ a ∈ H, g*a*g⁻¹ ∈ H'
def Transports (g : Sym R) (H H' : Acts R) := Sends g H H' ∧ Sends g⁻¹ H' H

namespace Transports
theorem inv (h : Transports g H H') : Transports g⁻¹ H' H := ⟨h.2,by rw [inv_inv]; exact h.1⟩
theorem one : Transports 1 H H := by
  constructor <;> intro a ha <;> simpa
theorem mul (h : Transports g H' H'') (h' : Transports k H H') : Transports (g*k) H H'' := by
  constructor
  · intro a ha; simpa only [_root_.mul_inv_rev,mul_assoc] using h.1 _ (h'.1 _ ha)
  intro a ha; simpa only [_root_.mul_inv_rev,inv_inv,mul_assoc] using h'.2 _ (h.2 _ ha)
def group (H : Acts R) : Subgroup (Sym R) where
  carrier := {g | Transports g H H}
  one_mem' := one
  mul_mem' := mul
  inv_mem' := inv
theorem zpow (h : Transports g H H) (n : ℤ) : Transports (g^n) H H := (group H).zpow_mem h n
theorem along (h : Transports g H H') (a : Sym R) (ha : a ∈ H') :
    ∃ b ∈ H, ∀ x : R, a (g x) = g (b x) := by
  refine ⟨_,h.2 _ ha,?_⟩
  intro x
  rw [inv_inv]
  exact (g.apply_symm_apply (a (g x))).symm
end Transports

end Katznelson.Lifting.Averaging.ZeroMean
end
