module
public import Revision.XVIdeal
public import Revision.XKBasis

/-! Rational polynomial faces specialize to ordinary integral shapes on the chosen filter. -/
@[expose] public section
noncomputable section
namespace Katznelson.Layers
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Substitutions RightGroup Filter

variable {I : Type} [Fintype I] [DecidableEq I]

theorem active (a : I → ℤ) : Shape 1 (fun A : Finset I => ∑ i ∈ A, a i) := by
  have h (D : Finset I) :
      Shape 1 (fun A : Finset I => ∑ i ∈ D, if i ∈ A then a i else 0) := by
    induction D using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using Shape.constant 1 (I:=I) 0
    | @insert i D hi ih =>
      simp only [Finset.sum_insert hi]
      have he : (fun A : Finset I => if i ∈ A then a i else 0) = bit {i} (a i) := by
        funext A
        simp [bit]
      apply Shape.add _ ih
      rw [he]
      exact .face _ _ (by simp)
  simpa [← Finset.sum_filter] using h Finset.univ

theorem affine_shape {g : R} {u : Filter ℤ} (hu : Good g u)
    (L : R →+ R) (hl : ∀ a, g ∣ L a) (v : I → R) (x : R) :
    ∀ᶠ n in u, Shape 1 (fun A : Finset I => value (L (x+∑ i ∈ A, v i)) n) := by
  filter_upwards [hu.integral (hl x),
    eventually_all.mpr (fun i => hu.integral (hl (v i)))] with n hn hv
  have he : (fun A : Finset I => value (L (x+∑ i ∈ A, v i)) n) =
      (fun _ => value (L x) n) + (fun A => ∑ i ∈ A, value (L (v i)) n) := by
    funext A
    have h : Polynomial.eval (n:ℚ) (L (x+∑ i ∈ A, v i)) =
        ((value (L x) n + ∑ i ∈ A, value (L (v i)) n : ℤ) : ℚ) := by
      simp [map_add,map_sum,Polynomial.eval_add,Polynomial.eval_finsetSum,hn,hv]
    unfold value at *
    rw [h,Int.floor_intCast]
    rfl
  rw [he]
  exact (Shape.constant _ _).add (active _)


end Katznelson.Layers
end
