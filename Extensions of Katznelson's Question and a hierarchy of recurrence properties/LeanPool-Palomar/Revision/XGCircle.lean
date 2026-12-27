module
public import Katznelson.FamilyWord

/-! Adjoining one arbitrary frequency to a commuting circle tower. -/
@[expose] public section
noncomputable section
namespace Katznelson.Flag
open Finset
open Set Filter Topology Function
open TopologicalSpace

open NilBohr.Alweiss
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {d : ℕ} {T : X ≃ₜ X}

def extend (T : X ≃ₜ X) (a : UnitAddCircle) : X × UnitAddCircle ≃ₜ X × UnitAddCircle :=
  T.prodCongr (Homeomorph.addLeft a)

theorem extra (hT : CircleTower d _ T) (a : UnitAddCircle) :
    CircleTower (d+1) _ (extend T a) := by
  refine CircleTower.step (S:=T) ?_ hT
  refine ⟨Prod.fst,fun b z => (z.1,b+z.2),continuous_fst,fun _ => rfl,
    continuous_snd.fst.prodMk (continuous_fst.add continuous_snd.snd),?_,?_,?_,?_⟩
  · exact fun x => Prod.ext rfl (zero_add x.2)
  · exact fun b c x => Prod.ext rfl (add_assoc b c x.2)
  · exact fun b x => Prod.ext rfl (add_left_comm b a x.2)
  exact fun x y h => ⟨y.2-x.2,Prod.ext h (sub_add_cancel _ _)⟩

omit [CompactSpace X] [T2Space X] in
theorem extra_iterate (n : ℕ) (x : X) (a : UnitAddCircle) :
    (extend T a)^[n] (x,0) = (T^[n] x, n • a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply',ih,iterate_succ_apply']
    exact Prod.ext rfl (succ_nsmul' ..).symm


end Katznelson.Flag
end
