module
public import Katznelson.Steps
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! Reduction from the finite rotation input to control of elementary
moves: one for each ordered axis and one for each row change. -/
@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation
open Finset Spin

def FiniteInput (m d : ℕ) (η δ : ℝ) : Prop :=
  ∃ Q : ℕ, 2 ≤ Q ∧ ∃ (E : Set (ZMod Q)) (f : ZMod Q → Spin),
    0 ∉ E ∧ Passes d η E ∧ ∀ e ∈ E, ∀ x, dist (f (x+e)) (rot (root m) * f x) < δ

variable {ι : Type} {A : ι → Type} [∀ i, AddCommGroup (A i)]
  {W : Type} [AddCommGroup W] {κ : ℝ}

def SmallReset (f : ((∀ i, A i) × W) → Spin) (κ : ℝ) : Prop :=
  ∀ (i : ι) (x : (∀ i, A i) × W) (u : ∀ i, A i), u ∈ supported A {i} →
    dist (f (x+(u,0))) (f x) ≤ κ

theorem SmallReset.bound {f : ((∀ i, A i) × W) → Spin} (h : SmallReset f κ)
    (T : Finset ι) (x : (∀ i, A i) × W) (u : ∀ i, A i) (hu : u ∈ supported A T) :
    dist (f (x+(u,0))) (f x) ≤ T.card * κ := by
  classical
  induction T using Finset.induction_on generalizing u with
  | empty =>
    have he : u = 0 := funext fun i => hu i (by simp)
    rw [he,show ((0 : (∀ i, A i)), (0:W)) = 0 from rfl,add_zero,dist_self]
    simp
  | @insert a T ha ih =>
    let b : ∀ i, A i := Pi.single a (u a)
    have hb : b ∈ supported A {a} := fun j hj => Pi.single_eq_of_ne (by simpa using hj) _
    have he : u-b ∈ supported A T := by
      intro j hj
      by_cases he : j = a
      · subst j; simp [b]
      rw [Pi.sub_apply,hu j (by simp [hj,he]),hb j (by simp [he]),sub_zero]
    have hw := h a (x+(u-b,0)) b hb
    have heq : ((u-b,0): (∀ i, A i) × W) + (b,0) = (u,0) :=
      Prod.ext (sub_add_cancel _ _) (zero_add _)
    rw [add_assoc,heq] at hw
    rw [card_insert_of_notMem ha,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm _ κ]
    exact (dist_triangle _ (f (x+(u-b,0))) _).trans (add_le_add hw (ih (u-b) he))

structure Board (m n r : ℕ) (κ : ℝ) where
  I : Type
  fi : Fintype I
  D : I → Type
  ad : ∀ i, AddCommGroup (D i)
  U : Type
  au : AddCommGroup U
  fin : Finite ((∀ i, D i) × U)
  size : 2 ≤ Nat.card ((∀ i, D i) × U)
  cyc : IsAddCyclic ((∀ i, D i) × U)
  v : Fin n → (∀ i, D i)
  w : Fin n → U
  f : ((∀ i, D i) × U) → Spin
  small : SmallReset f κ
  main : ∀ (p : Axis n r) x,
    dist (f (x+(v p.lead,p.delta w))) (rot (root m) * f x) ≤ κ
  nz : ∀ p : Axis n r, p.delta w ≠ 0

attribute [instance] Board.fi Board.ad Board.au

def Available (m : ℕ) : Prop :=
  ∀ κ : ℝ, 0 < κ → ∃ r : ℕ, ∀ n : ℕ, 0 < n → Nonempty (Board m n r κ)

end Katznelson.FiniteRotation
end
