module
public import Revision.ZHead

/-! The symmetries of a measured extension form a group. -/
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
structure Respect (Y : Base φ) (g : Sym R) : Prop where
  state : ∀ x, φ.m (g x) = φ.m x
  eqv : ∀ x, g (Y.e x) = Y.e (g x)

namespace Respect
variable {g k : Sym R}

theorem one : Respect Y 1 := ⟨fun _ => rfl,fun _ => rfl⟩
theorem mul (h : Respect Y g) (h' : Respect Y k) : Respect Y (g*k) :=
  ⟨fun x => (h.state (k x)).trans (h'.state x),fun x =>
    (congrArg g (h'.eqv x)).trans (h.eqv (k x))⟩

theorem inv (h : Respect Y g) : Respect Y g⁻¹ := by
  change Respect Y g.symm
  constructor
  · intro x; simpa using (h.state (g.symm x)).symm
  intro x
  apply g.injective
  rw [g.apply_symm_apply,h.eqv,g.apply_symm_apply]

def group (Y : Base φ) : Subgroup (Sym R) where
  carrier := {g | Respect Y g}
  one_mem' := one
  mul_mem' := mul
  inv_mem' := inv
theorem zpow (h : Respect Y g) (n : ℤ) : Respect Y (g^n) := (group Y).zpow_mem h n
theorem mem (h : Respect Y g) {x : R} (hx : x ∈ Y.S) : g x ∈ Y.S := by
  have ht := Y.mem (g x)
  rwa [← h.eqv,Y.fix _ hx] at ht

theorem rotate (h : Respect Y g) (u v : ι → R) (x : R) :
    g (Y.K u v x) = Y.K (g ∘ u) (g ∘ v) (g x) :=
  Y.kernel_move (H:={g}) (by rintro a ha; rw [Set.mem_singleton_iff] at ha; exact ha ▸ h.eqv)
    (Set.mem_singleton _) u v x
end Respect

end Katznelson.Lifting.Averaging.ZeroMean
end
