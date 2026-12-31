module

public import PCoeff.Pivot

/-! # Skew symmetry of the signed height pairing -/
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


theorem order_pair (A : List (Fin k)) (h : A.Nodup) (hi : i ∈ A) (hj : j ∈ A) :
    position A (Pi.single i 1) j + position A (Pi.single j 1) i =
      if i = j then 0 else 1 := by
  induction A with
  | nil => contradiction
  | cons a A ih =>
    obtain ⟨ha,hA⟩ := List.nodup_cons.mp h
    by_cases he : i = a
    · subst i
      by_cases he : j = a
      · subst j; simp [position]
      simp [position,he,Ne.symm he,pos_other A ha]
    by_cases hf : j = a
    · subst j; simp [position,he,pos_other A ha]
    simpa only [position,he,hf,↓reduceIte,zero_add,Pi.single_eq_of_ne (Ne.symm he),Pi.single_eq_of_ne (Ne.symm hf)]
      using ih hA ((List.mem_cons.mp hi).resolve_left he) ((List.mem_cons.mp hj).resolve_left hf)

theorem skew (hp : p.Valid) : (form p)ᵀ = - form p := by
  ext i j
  rw [transpose_apply,neg_apply,basis_form,basis_form,height_eq,height_eq,up,up,dn,dn]
  linarith only [order_pair p.top hp.1 (hp.2.2 i).1 (hp.2.2 j).1,
    order_pair p.bottom hp.2.1 (hp.2.2 i).2 (hp.2.2 j).2]

end Suspend

end PMix.Fixed
