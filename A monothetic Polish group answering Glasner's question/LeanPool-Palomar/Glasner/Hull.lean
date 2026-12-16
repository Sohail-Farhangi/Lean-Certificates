module
public import Glasner.Aut
public import Katznelson.Dynamics

/-! The closure of a cyclic group in the homeomorphism group is separable,
completely metrizable and commutative. -/
@[expose] public section
noncomputable section
namespace Katznelson.Glasner
open Topology TopologicalSpace Set

variable {X : Type} [TopologicalSpace X]

theorem powers (A : System X) (n : ℤ) :
    A.homeo 1 ^ n = A.homeo n := by
  induction n using Int.induction_on with
  | zero =>
    rw [zpow_zero]
    exact Homeomorph.ext fun x => (A.zero x).symm
  | succ i ih =>
    rw [zpow_add,ih,zpow_one]
    exact Homeomorph.ext fun x => (A.add _ _ x).symm
  | pred i ih =>
    rw [zpow_sub,ih,zpow_one,sub_eq_add_neg]
    exact Homeomorph.ext fun x => (A.add _ _ x).symm

variable [CompactSpace X] [MetrizableSpace X] (g : X ≃ₜ X)

abbrev hull := (Subgroup.zpowers g).topologicalClosure

def gen : hull g := ⟨g,(Subgroup.zpowers g).le_topologicalClosure (Subgroup.mem_zpowers g)⟩

theorem dense_powers : DenseRange (fun n : ℤ => gen g ^ n) := by
  intro x
  apply closure_subtype.mpr
  rw [← range_comp]
  have hx : x.val ∈ ((hull g) : Set (X ≃ₜ X)) := x.property
  unfold hull at hx
  rw [Subgroup.topologicalClosure_coe,Subgroup.coe_zpowers] at hx
  exact hx

theorem hull_polish : PolishSpace (hull g) := by
  have : IsCompletelyMetrizableSpace (X ≃ₜ X) := aut_complete
  have : IsCompletelyMetrizableSpace (hull g) :=
    (Subgroup.zpowers g).isClosed_topologicalClosure.isCompletelyMetrizableSpace
  have : SeparableSpace (hull g) := (dense_powers g).separableSpace continuous_of_discreteTopology
  infer_instance

theorem hull_comm (x y : hull g) : x * y = y * x := by
  have : PolishSpace (hull g) := hull_polish g
  have hd := dense_powers g
  have hp (n : ℤ) : (fun w : hull g => gen g ^ n * w) = fun w => w * gen g ^ n :=
    hd.equalizer (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)
      (funext fun k => zpow_mul_comm _ _ _)
  have he : (fun w : hull g => w * y) = fun w => y * w :=
    hd.equalizer (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)
      (funext fun n => congrFun (hp n) y)
  exact congrFun he x

end Katznelson.Glasner
end
