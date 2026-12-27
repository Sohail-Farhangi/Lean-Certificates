module
public import Revision.XAFactorial
public import Revision.XATop

/-! Cancel the factorial at top order by dividing an input direction in the domain. -/
@[expose] public section
noncomputable section
namespace Katznelson.Additive
open Finset
open Set Filter Topology Function
open TopologicalSpace

variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {p q : A → B} {d : ℕ}

theorem lower_degree (hd : Divided A) (hp : Fits (d+1) p) (hq : Fits (d+1) q)
    (he : ∀ x, (d+1).factorial • q x = leading (d+1) p x) : Fits d (p-q) := by
  rw [fits_iff]
  intro t ht
  match t with
  | [] => simp at ht
  | a::t =>
    let m := (d+1).factorial
    obtain ⟨b,rfl⟩ := hd a m (Nat.factorial_pos _)
    have hb : (b::t).length = d+1 := ht
    rw [top_scale (hp.sub hq) t ht,walk_sub,smul_sub]
    have hv : (smulAddHom ℕ B m) ∘ q = leading (d+1) p := funext he
    have hx (x : A) : m • walk (b::t) q x = m • walk (b::t) p x := by
      have hh := leading_walk hp (b::t) hb x
      rw [← hv,walk_map] at hh
      exact hh
    funext x
    rw [Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,hx,sub_self]
    rfl


end Katznelson.Additive
end
