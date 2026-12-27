module
public import Revision.XAArithmetic

/-! Finitely many finite-degree tests admit a common degree bound, also in dependent products. -/
@[expose] public section
noncomputable section
namespace Katznelson.Additive
open Finset
open Set Filter Topology Function
open TopologicalSpace


variable {A I : Type} [AddCommGroup A] {B : I → Type} [∀ i, AddCommGroup (B i)]

theorem fits_pi {p : A → ∀ i, B i} {d : ℕ}
    (h : ∀ i, Fits d (fun x => p x i)) : Fits d p := by
  induction d generalizing p with
  | zero =>
    apply fits_zero.mpr
    exact fun x => funext fun i => fits_zero.mp (h i) x
  | succ d ih =>
    rw [Fits]
    exact fun a => ih fun i => h i a


end Katznelson.Additive
end
