module
public import Revision.MSkew

/-! Explicit invertible coordinates for the next compact fiber. -/
@[expose] public section
noncomputable section
namespace Katznelson.Stack
open Finset
open Set TopologicalSpace Filter Topology Function
open Hull Hull.Motion
open CentralShift DualGraph Drive
open scoped Matrix.Norms.L2Operator Tower.Chain



variable {n k : ℕ} {g : Motion (X n)} {d : Base}
    {Y : Type} [TopologicalSpace Y] {S : System Y}

namespace Model
variable (C : Model g (k+1) S) (hk : k < n)
def pairMap (x : Y) : Trunc n k × Pool := (take k (C.r x),(C.r x).2 ⟨k,hk⟩)

theorem pairMap_cont : Continuous (C.pairMap hk) :=
  ((take_cont k).comp C.sec).prodMk ((continuous_apply _).comp C.sec.snd)

theorem pairMap_inj : Injective (C.pairMap hk) := by
  intro x y h
  have ht : Agree k (C.r x) (C.r y) := take_eq.mp (congrArg Prod.fst h)
  have he : Agree (k+1) (C.r x) (C.r y) := by
    refine ⟨ht.1,fun i hi => ?_⟩
    by_cases hg : i.val = k
    · rw [show i = (⟨k,hk⟩ : Fin n) from Fin.ext hg]
      exact congrArg Prod.snd h
    exact ht.2 _ (by omega)
  simpa only [C.right] using (C.pair _ _).mpr he

theorem pairMap_onto : Surjective (C.pairMap hk) := by
  rintro ⟨z,v⟩
  let x : X n := (z.val.1,fun i => if i.val = k then v else z.val.2 i)
  have h : Agree k x z.val := ⟨rfl,fun i hi => ite_eq_right hi.ne⟩
  refine ⟨C.p x,Prod.ext ?_ ?_⟩
  · exact (take_eq.mpr ((C.splits x).down (by omega : k ≤ k+1))).trans
      ((take_eq.mpr h).trans (take_val z))
  exact ((C.splits x).2 ⟨k,hk⟩ (Nat.lt_succ_self _)).trans (ite_eq_left rfl)

end Model

end Katznelson.Stack
end
