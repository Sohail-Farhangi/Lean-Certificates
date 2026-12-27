module
public import Revision.XAActive

/-! Every idempotent limit of shifts fixes every finite-degree polynomial. -/
@[expose] public section
noncomputable section
namespace Katznelson.Additive
open Finset
open Set Filter Topology Function
open TopologicalSpace


variable {A B : Type} [AddCommGroup A] [AddCommGroup B] [TopologicalSpace B]
    [IsTopologicalAddGroup B] [T2Space B] {u v : Transform A B} {d : ℕ} {p : A → B}

theorem active.sub (hu : active u) (p q : A → B) : u (p-q) = u p - u q := by
  refine closure_minimal (t := {t : Transform A B | t (p-q) = t p - t q}) ?_
    (isClosed_eq (continuous_apply _) ((continuous_apply _).sub (continuous_apply _))) hu
  rintro _ ⟨a,rfl⟩
  rfl

omit [AddCommGroup B] [IsTopologicalAddGroup B] in
theorem active.constant (hu : active u) (b : B) : u (fun _ => b) = fun _ => b := by
  refine closure_minimal (t := {t : Transform A B | t (fun _ => b) = fun _ => b}) ?_
    (isClosed_eq (continuous_apply _) continuous_const) hu
  rintro _ ⟨a,rfl⟩
  rfl

theorem active.decrease (hu : active u) (hp : Fits (d+1) p) : Fits d (u p - p) := by
  refine closure_minimal (t := {v : Transform A B | Fits d (v p-p)}) ?_
    ((fits_closed (A := A) (B := B) d).preimage (show Continuous (fun v : Transform A B => v p - p) from
      (continuous_apply p).sub continuous_const)) hu
  rintro _ ⟨a,rfl⟩
  exact hp a

theorem active.fixed (hu : active u) (he : u ∘ u = u) (hp : Fits d p) : u p = p := by
  induction d generalizing p with
  | zero =>
    have h : p = fun _ => p 0 := funext (fits_zero.mp hp)
    conv => lhs; rw [h]
    exact (hu.constant _).trans h.symm
  | succ d ih =>
    have ht := ih (hu.decrease hp)
    rw [hu.sub,show u (u p) = u p from congrFun he _,sub_self] at ht
    exact sub_eq_zero.mp ht.symm


end Katznelson.Additive
end
