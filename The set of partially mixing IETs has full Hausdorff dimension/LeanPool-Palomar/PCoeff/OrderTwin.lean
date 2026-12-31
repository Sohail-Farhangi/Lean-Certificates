module

public import PCoeff.OrderKink
public import PCoeff.EdgeRetro
public import PCoeff.Bent

/-! # Two time-separating versions of a broken seam -/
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


theorem Axis.fore (h : Axis p a b A B) (hj : j ∈ A) (hk : Kink A B j) :
    ∃ i, ∀ x : Fin k → ℝ, (∀ l, 0 < x l) → Break p x i j := by
  obtain ⟨i,hi,hd⟩ := hk
  obtain ⟨hi₁,hi₂⟩ := h.mid hi
  obtain ⟨hj₁,hj₂⟩ := h.mid hj
  refine ⟨i,fun x hx ↦ ?_⟩
  obtain ⟨ht',hb'⟩ := hd x hx
  obtain ⟨hu,hv⟩ := h.positions hi x
  obtain ⟨hw,hz⟩ := h.positions hj x
  refine ⟨by linarith only [hu,hw,ht'],?_,
    balanced h.1 h.2.1 h.2.2.1 h.2.2.2 hi₁ hi₂ hj₁ hj₂⟩
  unfold Rows.jump
  linarith only [hu,hv,hw,hz,ht',hb',hx i]

theorem Axis.rear (h : Axis p a b A B) (hj : j ∈ A) (hk : Kink B A j) :
    ∃ i, ∀ x : Fin k → ℝ, (∀ l, 0 < x l) → BackBreak p x i j := by
  obtain ⟨i,hi,hd⟩ := hk
  have hi := h.perm.mem_iff.mpr hi
  obtain ⟨hi₁,hi₂⟩ := h.mid hi
  obtain ⟨hj₁,hj₂⟩ := h.mid hj
  refine ⟨i,fun x hx ↦ ?_⟩
  obtain ⟨ht',hb'⟩ := hd x hx
  obtain ⟨hu,hv⟩ := h.positions hi x
  obtain ⟨hw,hz⟩ := h.positions hj x
  refine ⟨by linarith only [hv,hz,ht'],?_,
    balanced h.1 h.2.1 h.2.2.1 h.2.2.2 hi₁ hi₂ hj₁ hj₂⟩
  unfold Rows.jump
  linarith only [hu,hv,hw,hz,ht',hb',hx i]


end Order

end PMix.Fixed
