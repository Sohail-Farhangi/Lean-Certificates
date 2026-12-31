module

public import PCoeff.OrderThree

/-! # Three independent letters for any rank exceeding the rotation case -/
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


variable {z : Fin k → ℝ}
theorem Axis.independent (h : Axis p a b A B) (hn : ¬Flat p) (hx : ∀ i, 0 < x i)
    (hs : Separated p (height p z)) :
    ∃ v : Fin 3 → Fin k, Function.Injective
      (fun c : Fin 3 → ℤ ↦ ∑ i, c i • height p z (v i)) := by
  have he : A ≠ B := fun e ↦ hn ⟨a,b,A,e.symm ▸ h⟩
  have hh := h.1.1
  rw [h.2.2.1] at hh
  obtain ⟨i,hi,j,hj,hd⟩ :=
    descent (List.nodup_append'.mp (List.nodup_cons.mp hh).2).1 h.perm he
  have hj' : height p x i ≠ height p x j := by
    obtain ⟨ht',hb'⟩ := hd x hx
    obtain ⟨hu,hv⟩ := h.positions hi x
    obtain ⟨hw,hz⟩ := h.positions hj x
    rw [height_eq,height_eq,Suspend.up,Suspend.up,dn,dn]
    linarith only [hu,hv,hw,hz,ht',hb',hx i]
  let v : Fin 3 → Fin k := ![a,i,j]
  refine ⟨v,?_⟩
  intro c d hcd
  obtain ⟨h₁,h₂,h₃⟩ := h.three_zero hi hj hj' (c:=(c 0:ℝ)-d 0)
    (s:=(c 1:ℝ)-d 1) (t:=(c 2:ℝ)-d 2) (fun w ↦ by
      simpa [Fin.sum_univ_succ,v,add_assoc] using hs.zero_of_eq h.1 v c d hcd w)
  funext l
  have hl : l = 0 ∨ l = 1 ∨ l = 2 := by omega
  rcases hl with rfl|rfl|rfl
  · exact_mod_cast sub_eq_zero.mp h₁
  · exact_mod_cast sub_eq_zero.mp h₂
  exact_mod_cast sub_eq_zero.mp h₃

end Order

end PMix.Fixed
