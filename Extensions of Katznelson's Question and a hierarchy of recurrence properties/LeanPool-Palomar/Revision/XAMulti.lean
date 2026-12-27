module
public import Revision.XAPolar

/-! Package top differences as integer multilinear maps, without division in the target. -/
@[expose] public section
noncomputable section
namespace Katznelson.Additive
open Finset
open Set Filter Topology Function
open TopologicalSpace

variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {p q : A → B} {d : ℕ}

def polar (hp : Fits d p) : MultilinearMap ℤ (fun _ : Fin d => A) B :=
  MultilinearMap.mk' (fun v => walk (List.ofFn v) p 0)
    (fun v i x y => congrFun (update_walk hp v i x y) 0)
    (fun v i c x => by
      let L : A →+ B := AddMonoidHom.mk' (fun a => walk (List.ofFn (update v i a)) p 0)
        (fun x y => congrFun (update_walk hp v i x y) 0)
      exact map_zsmul L _ _)

theorem polar_diag (hp : Fits d p) (x : A) :
    polar hp (fun _ => x) = walk (List.replicate d x) p 0 := by
  change walk (List.ofFn (fun _ : Fin d => x)) p 0 = _
  rw [List.ofFn_const]


end Katznelson.Additive
end
