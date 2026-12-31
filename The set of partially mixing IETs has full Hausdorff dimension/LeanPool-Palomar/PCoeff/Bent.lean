module

public import PCoeff.Axis

/-! # The interior descent of any nonrotation standard order -/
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


theorem Axis.positions (h : Axis p a b A B) (hi : i ∈ A) (x : Fin k → ℝ) :
    position p.top x i = x a + position A x i ∧
    position p.bottom x i = x b + position B x i := by
  have hh := h.mid hi
  rw [h.2.2.1,h.2.2.2,position,position,ite_eq_right hh.1,ite_eq_right hh.2,
    position_in _ _ hi,position_in _ _ (h.perm.mem_iff.mp hi)]
  exact ⟨rfl,rfl⟩

theorem flat_or_bent (hp : Standard p) : Flat p ∨ Bent p := by
  obtain ⟨hp,a,b,U,V,hn,ht,hb⟩ := hp
  have h : Axis p a b U V := ⟨hp,hn,ht,hb⟩
  by_cases he : U = V
  · subst V; exact Or.inl ⟨a,b,U,h⟩
  have hh := hp.1
  rw [ht] at hh
  obtain ⟨i,hi,j,hj,hd⟩ :=
    descent (List.nodup_append'.mp (List.nodup_cons.mp hh).2).1 h.perm he
  obtain ⟨hi₁,hi₂⟩ := h.mid hi
  obtain ⟨hj₁,hj₂⟩ := h.mid hj
  refine Or.inr ⟨i,j,by simp [ht,hj₁.symm],by simp [hb,hj₂.symm],fun x hx ↦ ?_⟩
  obtain ⟨ht',hb'⟩ := hd x hx
  obtain ⟨hu,hv⟩ := h.positions hi x
  obtain ⟨hw,hz⟩ := h.positions hj x
  refine ⟨by linarith only [hu,hw,ht'],?_,balanced hp hn ht hb hi₁ hi₂ hj₁ hj₂⟩
  rw [Rows.jump,Rows.jump]
  linarith only [hu,hv,hw,hz,ht',hb',hx i]

end Order

end PMix.Fixed
