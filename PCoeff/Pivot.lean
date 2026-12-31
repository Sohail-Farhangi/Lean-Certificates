module

public import PCoeff.FlagNorm

/-! # The intersection form and the two distinguished labels -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Suspend
open PMix.Rauzy Matrix Finset
open scoped Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {e f : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {x y z : Fin k → ℝ} {t : ℝ} {i j : Fin k}


def form (p : Rows (Fin k)) := (LinearMap.toMatrix' (row p))ᵀ

theorem applied (p : Rows (Fin k)) (x : Fin k → ℝ) :
    x ᵥ* form p = height p x := by
  rw [form,vecMul_transpose,LinearMap.toMatrix'_mulVec]
  rfl

theorem basis_form (p : Rows (Fin k)) (i j : Fin k) :
    form p i j = height p (Pi.single i 1) j := by
  rw [← applied,single_vecMul,one_smul]
  rfl

theorem pos_other (A : List (Fin k)) (h : i ∉ A) :
    position A (Pi.single i 1) j = 0 := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    simp only [List.mem_cons,not_or] at h
    simp [position,Pi.single_eq_of_ne (Ne.symm h.1),ih h.2]

theorem Standard.pivot (hp : Standard p) : ∃ i j, form p i j = 1 := by
  obtain ⟨h,i,j,u,v,hn,ht,hb⟩ := hp
  have hh := h.1
  rw [ht] at hh
  refine ⟨i,j,?_⟩
  rw [basis_form,height_eq,up,dn,ht,hb,position,position]
  simp [hn.symm,pos_other _ (List.nodup_cons.mp hh).1]

end Suspend

end PMix.Fixed
