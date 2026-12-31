module

public import PCoeff.AbsoluteNondegenerate
public import PCoeff.Bent

/-! # The two extreme labels pair with every other label -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Order
open PMix.Rauzy
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {l : List (Arrow (Fin k))} {x : Fin k → ℝ} {u : ℝ} {a b i : Fin k}
  {A B V W : List (Fin k)}

open Matrix Finset
open scoped Matrix
variable {j : Fin k} {v : List (Arrow (Fin k))}

open PMix.Fixed.Edge Suspend

variable (h : Axis p a b A B)


theorem flip_form (hp : p.Valid) (i j : Fin k) : form p j i = -form p i j :=
  congrFun (congrFun (skew hp) i) j

theorem self_form (hp : p.Valid) (i : Fin k) : form p i i = 0 := by
  linarith only [flip_form hp i i]

include h
theorem Axis.left_form (hi : i ≠ a) : form p a i = 1 := by
  have hh := h.1.1
  rw [h.2.2.1] at hh
  have ha := (List.nodup_cons.mp hh).1
  have hb : a ∉ B := fun hm ↦ ha (List.mem_append_left _ (h.perm.mem_iff.mpr hm))
  have hi' : i ∈ b::B := by
    by_cases e : i = b
    · simp [e]
    exact List.mem_cons_of_mem _ (h.mem hi e).2
  rw [basis_form,height_eq,Suspend.up,dn,h.2.2.1,h.2.2.2,position,ite_eq_right hi,
    pos_other _ ha,show b::(B++[a]) = (b::B)++[a] from rfl,
    position_in _ _ hi',pos_other _ (by simp [h.2.1,hb])]
  simp

theorem Axis.right_form (hi : i ≠ b) : form p b i = -1 := by
  have hh := h.1.2.1
  rw [h.2.2.2] at hh
  have hb := (List.nodup_cons.mp hh).1
  have ha : b ∉ A := fun hm ↦ hb (List.mem_append_left _ (h.perm.mem_iff.mp hm))
  have hi' : i ∈ a::A := by
    by_cases e : i = a
    · simp [e]
    exact List.mem_cons_of_mem _ (h.mem e hi).1
  rw [basis_form,height_eq,Suspend.up,dn,h.2.2.1,h.2.2.2,show a::(A++[b]) = (a::A)++[b] from rfl,
    position_in _ _ hi',pos_other _ (by simp [h.2.1.symm,ha]),position,ite_eq_right hi,
    pos_other _ hb]
  simp

end Order

end PMix.Fixed
