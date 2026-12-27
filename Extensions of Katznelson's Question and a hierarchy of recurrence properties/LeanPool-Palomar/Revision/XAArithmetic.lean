module
public import Revision.XAOps
public import Revision.XATest

/-! Affine maps, sums and scalar multiples of finite-difference polynomials. -/
@[expose] public section
noncomputable section
namespace Katznelson.Additive
open Finset
open Set Filter Topology Function
open TopologicalSpace

variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {p q : A → B} {d : ℕ}

theorem constant (d : ℕ) (b : B) : Fits d (fun _ : A => b) :=
  (fits_zero.mpr fun _ => rfl).raise (Nat.zero_le _)

theorem Fits.sub (hp : Fits d p) (hq : Fits d q) : Fits d (p-q) := by
  rw [sub_eq_add_neg]
  exact hp.add (hq.map (-AddMonoidHom.id B))

theorem affine (L : A →+ B) : Fits 1 L := by
  rw [Fits]
  intro a
  apply fits_zero.mpr
  intro x
  simp [inc_def]

theorem Fits.shifted (hp : Fits d p) (a : A) : Fits d (shift a p) := by
  induction d generalizing p with
  | zero =>
    apply fits_zero.mpr
    exact fun x => (fits_zero.mp hp (x+a)).trans (fits_zero.mp hp (0+a)).symm
  | succ d ih =>
    rw [Fits]
    intro b
    rw [show inc b (shift a p) = shift a (inc b p) by
      ext; simp [inc_def,shift,add_assoc,add_comm a b]]
    exact ih (hp b)

theorem Fits.total {I : Type} (D : Finset I) (v : I → A → B)
    (h : ∀ i ∈ D, Fits d (v i)) : Fits d (fun x => ∑ i ∈ D, v i x) := by
  classical
  induction D using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact constant _ _
  | @insert i D hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))


end Katznelson.Additive
end
