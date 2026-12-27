module
public import Revision.Base

/-! Every periodic word descends to its odometer coordinate. -/
@[expose] public section
noncomputable section
namespace Katznelson.Drive
open Finset
open scoped Tower.Chain
open Set TopologicalSpace Filter Topology


variable {X : Type}

theorem per_eq {f : ℤ → X} {N : ℕ} (hp : Function.Periodic f N)
    (a b : ℤ) (h : (a : ZMod N) = b) : f a = f b := by
  obtain ⟨k,hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub a b N).mp h
  have he := hp.int_mul k a
  rwa [Int.cast_id,mul_comm,← hk,add_sub_cancel,eq_comm] at he

namespace Periods
variable (P : Periods)

def lift (j : ℕ) (f : ℤ → X) (x : P.Base) := f (P.coord j x).val

theorem lift_cont [TopologicalSpace X] (j : ℕ) (f : ℤ → X) : Continuous (P.lift j f) :=
  (continuous_of_discreteTopology (f := fun a : ZMod (P.T j) => f a.val)).comp (P.coord_cont j)

theorem lift_point (j : ℕ) {f : ℤ → X} (h : Function.Periodic f (P.T j)) (x : ℤ) :
    P.lift j f (P.point x) = f x := by
  apply per_eq h
  rw [Int.cast_natCast,ZMod.natCast_zmod_val,P.coord_point]

theorem realize (j : ℕ) (x : P.Base) :
    P.coord j (P.point (P.coord j x).val) = P.coord j x := by simp

end Periods

end Katznelson.Drive
end
