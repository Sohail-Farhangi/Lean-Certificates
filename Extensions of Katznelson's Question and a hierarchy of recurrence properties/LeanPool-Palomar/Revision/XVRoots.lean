module
public import Revision.XVInitial
public import Revision.XVDen

/-! The congruence conditions form a proper ideal of the rational polynomial ring. -/
@[expose] public section
noncomputable section
namespace Katznelson.Layers
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Substitutions RightGroup Filter

variable {u : Filter ℤ} {p q : R}

theorem Root.add (hp : Root u p) (hq : Root u q) : Root u (p + q) := by
  intro m hm
  filter_upwards [hp m hm,hq m hm] with n h k
  obtain ⟨a,ha,h⟩ := h
  obtain ⟨b,hb,k⟩ := k
  exact ⟨a+b,by rw [Polynomial.eval_add,ha,hb,Int.cast_add],dvd_add h k⟩

theorem Root.mul (hq : Root u q) (p : R) : Root u (p * q) := by
  intro m hm
  obtain ⟨d,hd,h⟩ := clears p
  filter_upwards [hq (d*m) (mul_pos hd hm)] with n hn
  obtain ⟨a,ha,b,hb⟩ := hn
  obtain ⟨c,hc⟩ := h n
  refine ⟨m*(c*b),?_,dvd_mul_right _ _⟩
  rw [Polynomial.eval_mul,ha,hb]
  push_cast
  rw [← hc]
  ring

def roots (u : Filter ℤ) : Ideal R where
  carrier := {q | Root u q}
  zero_mem' m _ := Eventually.of_forall (fun _ => ⟨0,by simp,dvd_zero _⟩)
  add_mem' := fun hp hq => Root.add hp hq
  smul_mem' := fun p _ hq => Root.mul hq p

theorem proper [u.NeBot] : ¬ Root u 1 := by
  intro h
  obtain ⟨n,a,ha,h⟩ := (h 2 (by decide)).exists
  rw [Polynomial.eval_one] at ha
  have e : a = 1 := by exact_mod_cast ha.symm
  rw [e] at h
  exact (by decide : ¬ ((↑(2:ℕ) : ℤ) ∣ 1)) h

end Katznelson.Layers
end
