module
public import Revision.XIJet

/-! Evaluation to order two is linear over the coefficient ring. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Polynomial

variable {A : Type} [CommRing A]

def jets (x : A) : Polynomial A →ₗ[A] Jet A where
  toFun p := (p.eval x, (derivative p).eval x, (derivative (derivative p)).eval x)
  map_add' := by intros; simp [Prod.mk_add_mk]
  map_smul' := by intros; simp [Prod.smul_mk]

theorem jets_mul (x : A) (p q : Polynomial A) :
    jets x (p*q) =
      ((jets x p).1 * (jets x q).1,
      (jets x p).2.1 * (jets x q).1 + (jets x p).1 * (jets x q).2.1,
      (jets x p).2.2 * (jets x q).1 + 2 * (jets x p).2.1 * (jets x q).2.1 +
        (jets x p).1 * (jets x q).2.2) := by
  simp [jets,derivative_mul]
  ring

theorem jets_cube (x : A) {p : Polynomial A} (hp : (X - C x) ^ 3 ∣ p) :
    jets x p = 0 := by
  obtain ⟨p,rfl⟩ := hp
  simp [jets,show (3 : ℕ) = 2+1 from rfl,pow_succ,derivative_mul]


end Katznelson.Substitutions
end
