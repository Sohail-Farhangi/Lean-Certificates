module

public import NilBohr.ComponentsDefs

/-!
# Lifting a polynomial sequence to a covering group

The difference equation v(n+1) = w(n)v(n) can be integrated recursively
from its initial value. This gives polynomial lifts through arbitrary
surjective group homomorphisms, without a choice of continuous section.
-/

@[expose] public section
noncomputable section

namespace NilBohr.NilSystems.Components

open Filter Function Arithmetic
open scoped Topology

variable {H G : Type} [Group H] [Group G]

/-- Lift a polynomial sequence with prescribed lift of the initial value.
One extra difference is allowed because a constant in the kernel may be
prescribed even when the base sequence is identically one. -/
theorem lift_diff (p : H →* G) (hp : Surjective p) (k : ℕ) (f : ℕ → G)
    (hf : ∀ n, diff^[k] f n = 1) (x : H) (hx : p x = f 0) :
    ∃ g : ℕ → H, g 0 = x ∧ (∀ n, p (g n) = f n) ∧ ∀ n, diff^[k+1] g n = 1 := by
  induction k generalizing f x with
  | zero =>
    refine ⟨fun _ => x,rfl,fun n => ?_,fun n => ?_⟩
    · change ∀ n, f n = 1 at hf
      rw [hx,hf,hf]
    · exact mul_inv_cancel _
  | succ k ih =>
    obtain ⟨y,hy⟩ := hp (diff f 0)
    have hd (n : ℕ) : diff^[k] (diff f) n = 1 := by
      rw [← iterate_succ_apply]
      exact hf n
    obtain ⟨w,_,hw,hpoly⟩ := ih _ hd y hy
    let g : ℕ → H := Nat.rec x (fun n z => w n * z)
    have step (n : ℕ) : g (n+1) = w n * g n := rfl
    have he : diff g = w := by
      funext n
      rw [diff,step,mul_inv_cancel_right]
    refine ⟨g,rfl,?_,fun n => ?_⟩
    · intro n
      induction n with
      | zero => exact hx
      | succ n h => rw [step,map_mul,hw,h,diff,inv_mul_cancel_right]
    · rw [iterate_succ_apply,he]
      exact hpoly n

/-- Polynomial sequences based at the identity lift to polynomial sequences
based at the identity. -/
theorem PolynomialOrbit.lift {f : ℕ → G} (hf : PolynomialOrbit f) (h0 : f 0 = 1)
    (p : H →* G) (hp : Surjective p) :
    ∃ g : ℕ → H, g 0 = 1 ∧ PolynomialOrbit g ∧ ∀ n, p (g n) = f n := by
  obtain ⟨k,hk⟩ := hf
  obtain ⟨g,hg,he,hd⟩ := lift_diff p hp k f hk 1 ((map_one p).trans h0.symm)
  exact ⟨g,hg,⟨k+1,hd⟩,he⟩

end NilBohr.NilSystems.Components
