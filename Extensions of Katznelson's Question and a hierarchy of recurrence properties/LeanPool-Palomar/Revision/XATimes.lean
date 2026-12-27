module
public import Revision.XAArithmetic

/-! The product bound by the finite-difference product rule. -/
@[expose] public section
noncomputable section
namespace Katznelson.Additive
open Finset
open Set Filter Topology Function
open TopologicalSpace


variable {A E : Type} [AddCommGroup A] [CommRing E] {p q : A → E} {d e : ℕ}

theorem Fits.times (hp : Fits d p) (hq : Fits e q) :
    Fits (d+e) (fun x => p x * q x) := by
  induction d generalizing p e q with
  | zero =>
    rw [Nat.zero_add,show (fun x => p x * q x) = AddMonoidHom.mulLeft (p 0) ∘ q by
      funext x; rw [fits_zero.mp hp x]; rfl]
    exact hq.map _
  | succ d ih =>
    induction e generalizing q with
    | zero =>
      rw [Nat.add_zero,show (fun x => p x * q x) = AddMonoidHom.mulRight (q 0) ∘ p by
        funext x; rw [fits_zero.mp hq x]; rfl]
      exact hp.map _
    | succ e jt =>
      rw [← Nat.add_assoc,Fits]
      intro a
      have ha := ih (hp a) (hq.shifted a)
      rw [show d+(e+1)=d+1+e by omega] at ha
      have he : inc a (fun x => p x * q x) =
          (fun x => inc a p x * shift a q x) + (fun x => p x * inc a q x) := by
        ext; simp [inc_def,shift]; ring
      rw [he]
      exact ha.add (jt (hq a))


end Katznelson.Additive
end
