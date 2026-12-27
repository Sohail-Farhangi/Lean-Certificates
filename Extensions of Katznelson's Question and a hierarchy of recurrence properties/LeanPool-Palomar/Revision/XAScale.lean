module
public import Revision.XASwitch

/-! The leading difference under dilation of every input scales by the appropriate power. -/
@[expose] public section
noncomputable section
namespace Katznelson.Additive
open Finset
open Set Filter Topology Function
open TopologicalSpace

variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {p q : A → B} {d : ℕ}

theorem scale_walk (hp : Fits d p) (t : List A) (e : t.length = d)
    (k : ℤ) (x : A) :
    walk t (fun a => p (k • a)) x = k^d • walk t p x := by
  let L := smulAddHom ℤ A k
  change walk t (p ∘ L) x = _
  rw [walk_pre,Function.comp_apply,top_const hp _ (by simpa using e),top_const hp _ e]
  subst d
  have h := (polar hp).map_smul_univ (fun _ => k) t.get
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at h
  change walk (List.ofFn (L ∘ t.get)) p 0 = _ at h
  change walk (List.map L t) p 0 = k^t.length • walk t p 0
  have h' : walk (List.ofFn (L ∘ t.get)) p 0 =
      k^t.length • walk (List.ofFn t.get) p 0 := h
  rwa [← List.map_ofFn,List.ofFn_get] at h'

theorem diagonal_line (x : A) (d : ℕ) (p : A → B) :
    walk (List.replicate d x) p 0 =
      walk (List.replicate d (1:ℤ)) (fun j : ℤ => p (j • x)) 0 := by
  let L := (smulAddHom ℤ A).flip x
  change _ = walk _ (p ∘ L) _
  rw [walk_pre,Function.comp_apply,List.map_replicate,map_zero]
  rw [show L 1 = x by change (1:ℤ) • x = x; simp]


end Katznelson.Additive
end
