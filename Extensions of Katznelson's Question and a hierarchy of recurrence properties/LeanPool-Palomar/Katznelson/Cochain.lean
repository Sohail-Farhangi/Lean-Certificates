module
public import Katznelson.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Abel

/-! Appendix B, entirely discrete proof. We work dually with
augmented cochains on ordered lists. No distinctness condition is
imposed on vertices; this simplifies the prism formula. -/
@[expose] public section
noncomputable section
namespace Katznelson.Hamming
open Finset

variable {X Y : Type} {p : ℕ}
abbrev Co (X : Type) (p : ℕ) := List X → ZMod p

def front (x : X) (f : Co X p) : Co X p := fun l => f (x::l)
def pull (u : X → Y) (f : Co Y p) : Co X p := fun l => f (l.map u)

def bd (f : Co X p) : Co X p
  | [] => 0
  | x::l => f l - bd (front x f) l

@[simp] theorem bd_nil (f : Co X p) : bd f [] = 0 := rfl
theorem bd_cons (f : Co X p) (x : X) (l : List X) :
    bd f (x::l) = f l - bd (front x f) l := rfl

theorem bd_add (f g : Co X p) : bd (f+g) = bd f + bd g := by
  funext l
  induction l generalizing f g with
  | nil => simp
  | cons x l ih =>
    simp only [Pi.add_apply,bd_cons,show front x (f+g) = front x f + front x g from rfl]
    rw [ih,Pi.add_apply]
    abel

theorem bd_sub (f g : Co X p) : bd (f-g) = bd f - bd g := by
  rw [eq_sub_iff_add_eq,← bd_add,sub_add_cancel]

theorem bd_mul (c : ZMod p) (f : Co X p) : bd (fun l => c * f l) = fun l => c * bd f l := by
  funext l
  induction l generalizing f with
  | nil => simp
  | cons x l ih =>
    rw [bd_cons,bd_cons,mul_sub]
    exact congrArg (c*f l - ·) (ih (front x f))

theorem front_bd (x : X) (f : Co X p) : front x (bd f) = f - bd (front x f) := rfl

theorem bd_sq (f : Co X p) : bd (bd f) = 0 := by
  funext l
  induction l generalizing f with
  | nil => rfl
  | cons x l ih =>
    rw [bd_cons,front_bd,bd_sub,Pi.sub_apply,ih]
    simp

theorem bd_pull (u : X → Y) (f : Co Y p) : bd (pull u f) = pull u (bd f) := by
  funext l
  induction l generalizing f with
  | nil => rfl
  | cons x l ih =>
    rw [bd_cons,show front x (pull u f) = pull u (front (u x) f) from rfl,ih]
    rfl

theorem bd_congr {l : List X} {f g : Co X p}
    (h : ∀ r : List X, r.Sublist l → r.length+1 = l.length → f r = g r) :
    bd f l = bd g l := by
  induction l generalizing f g with
  | nil => rfl
  | cons x l ih =>
    rw [bd_cons,bd_cons,h l (List.Sublist.refl l |>.cons x) rfl]
    exact congrArg (g l - ·) (ih fun r hr he =>
      h (x::r) (hr.cons_cons x) (congrArg Nat.succ he))

end Katznelson.Hamming
end
