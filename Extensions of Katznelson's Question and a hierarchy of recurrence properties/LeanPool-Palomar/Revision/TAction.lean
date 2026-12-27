module
public import Revision.TRank

/-! Physical translations before a change of coordinates. -/
@[expose] public section
noncomputable section
namespace Katznelson.Stack
open Finset
open Set TopologicalSpace Filter Topology Function
open Hull Hull.Motion
open CentralShift DualGraph Drive
open scoped Matrix.Norms.L2Operator Tower.Chain


variable {n : ℕ}
def drift (b : Base) : Motion (X n) := (⟨⟨fun x => (b+x.1,x.2),fun x => (-b+x.1,x.2),
  fun x => by simp,fun x => by simp⟩, (continuous_const.add continuous_fst).prodMk continuous_snd,
  (continuous_const.add continuous_fst).prodMk continuous_snd⟩ : X n ≃ₜ X n)
def L (a : Fiber n) : Motion (X n) := (⟨⟨fun x => (x.1,a*x.2),fun x => (x.1,a⁻¹*x.2),
  fun x => by simp,fun x => by simp⟩, continuous_fst.prodMk (continuous_const.mul continuous_snd),
  continuous_fst.prodMk (continuous_const.mul continuous_snd)⟩ : X n ≃ₜ X n)
def D (n : ℕ) : Motion (X n) := drift (drum.point 1)
def single (i : Fin n) (u : Pool) : Fiber n := Function.update 1 i u
def key (i : Fin n) (d : Token) := single i (sign d)
def J (i : Fin n) (d : Token) := L (key i d)

@[simp] theorem drift_apply (b : Base) (x : X n) : (drift b).home x = (b+x.1,x.2) := rfl
@[simp] theorem L_apply (a : Fiber n) (x : X n) : (L a).home x = (x.1,a*x.2) := rfl
@[simp] theorem single_same (i : Fin n) (u) : single i u i = u := update_self ..
theorem single_other {i j : Fin n} (u) (h : j ≠ i) : single i u j = 1 := update_of_ne h _ _

theorem key_ctr (i : Fin n) (d : Token) (x : Fiber n) : key i d * x = x * key i d := by
  funext j
  by_cases hj : j = i
  · subst j
    simp only [Pi.mul_apply,key,single_same,ctr]
  simp [key,single_other _ hj]

@[simp] theorem J_zero (i : Fin n) : J i 0 = 1 := by
  apply eq_of_home
  intro x
  simp [J,key,single]

theorem J_add (i : Fin n) (d e : Token) : J i (d+e) = J i d * J i e := by
  have hh : key i (d+e) = key i d * key i e := by
    funext j
    by_cases hj : j = i
    · subst j; simp [key]
    simp [key,single_other _ hj]
  apply eq_of_home
  intro x
  simp [J,hh,mul_assoc]

theorem D_tri : Tri (D n) (drum.point 1) := ⟨fun _ => rfl,fun _ _ _ _ => rfl⟩

theorem D_pow (k : ℕ) : (D n)^k = drift (drum.point (k:ℤ)) := by
  induction k with
  | zero => apply eq_of_home; simp
  | succ k ih =>
    rw [pow_succ,ih]
    apply eq_of_home
    simp [D,add_assoc]

end Katznelson.Stack
end
