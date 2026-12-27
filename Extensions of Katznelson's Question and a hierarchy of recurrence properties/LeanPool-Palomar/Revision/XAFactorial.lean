module
public import Revision.XAScale

/-! Polarization by one-dimensional forward differences; the output is multiplied by the factorial, never divided. -/
@[expose] public section
noncomputable section
namespace Katznelson.Additive
open Finset
open Set Filter Topology Function
open TopologicalSpace

variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {p q : A → B} {d : ℕ}

def leading (d : ℕ) (p : A → B) : A → B := fun x => walk (List.replicate d x) p 0

theorem leading_walk (hp : Fits d p) (t : List A) (ht : t.length = d) (x : A) :
    walk t (leading d p) x = d.factorial • walk t p x := by
  unfold leading
  have hlin : (fun x => walk (List.replicate d x) p 0) =
      fun x => walk (List.replicate d (1:ℤ)) (fun j => p (j • x)) 0 :=
    funext fun x => diagonal_line x d p
  rw [hlin]
  rw [walk_switch t (List.replicate d (1:ℤ)) (fun (a : A) (j : ℤ) => p (j • a))]
  let F := (smulAddHom ℤ B).flip (walk t p x)
  have he : (fun j : ℤ => walk t (fun a => p (j • a)) x) = F ∘ (fun j : ℤ => j^d) :=
    funext fun j => scale_walk hp t ht j x
  rw [he,walk_map,walk_same,fwdDiff_iter_eq_factorial]
  change (↑d.factorial : ℤ) • walk t p x = _
  rw [natCast_zsmul]


end Katznelson.Additive
end
