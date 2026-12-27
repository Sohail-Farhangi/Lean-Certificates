module
public import Revision.XAArithmetic
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.Data.List.FinRange

/-! Top-order differences are additive in each direction, even for torsion targets. -/
@[expose] public section
noncomputable section
namespace Katznelson.Additive
open Finset
open Set Filter Topology Function
open TopologicalSpace

variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {p q : A → B} {d : ℕ}

theorem inc_sum (hp : Fits 1 p) (x y : A) : inc (x+y) p = inc x p + inc y p := by
  funext u
  have h := (fits_zero.mp (hp y) (u+x)).trans (fits_zero.mp (hp y) u).symm
  rw [Pi.add_apply,← h]
  simp only [inc_def,← add_assoc]
  abel

theorem update_walk (hp : Fits d p) (v : Fin d → A) (i : Fin d) (x y : A) :
    walk (List.ofFn (update v i (x+y))) p =
      walk (List.ofFn (update v i x)) p + walk (List.ofFn (update v i y)) p := by
  induction d generalizing p with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    cases i using Fin.cases with
    | zero =>
      have hh : Fits (1+(List.ofFn (fun i : Fin d => v i.succ)).length) p := by
        rwa [List.length_ofFn,Nat.add_comm]
      simp only [List.ofFn_succ,update_self,update_of_ne (Fin.succ_ne_zero _),walk_cons]
      exact inc_sum (Fits.reduce _ hh) _ _
    | succ i =>
      have he (a : A) : (fun j : Fin d => update v i.succ a j.succ) =
          update (fun j : Fin d => v j.succ) i a := by
        funext j
        by_cases e : j = i <;> simp [e]
      simp only [List.ofFn_succ,update_of_ne (Fin.succ_ne_zero i).symm,he,walk]
      exact ih (hp (v 0)) _ _


end Katznelson.Additive
end
