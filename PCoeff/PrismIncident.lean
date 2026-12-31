module

public import PCoeff.PrismParity

/-! # The two contestants have odd intersection number -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Pairs

variable {e : Arrow (Fin k)}

theorem before_last (hn : (A++[i]).Nodup) (hj : j ∈ A++[i]) (h : i ≠ j) :
    position (A++[i]) (Pi.single i 1) j = 0 := by
  have hi : i ∉ A := fun ht ↦ hn.disjoint ht List.mem_cons_self
  have hj' : j ∈ A := (List.mem_append.mp hj).resolve_right (by simp [h.symm])
  rw [position_in _ _ hj',pos_other _ hi]

theorem counts_last (hn : (A++[i]).Nodup) (hj : j ∈ A++[i]) (h : i ≠ j) :
    position (A++[i]) (Pi.single j 1) i = 1 := by
  have hi : i ∈ A++[i] := by simp
  have he := order_pair _ hn hi hj
  rw [ite_eq_right h,before_last hn hj h,zero_add] at he
  exact he

theorem odd_step (hp : p.Valid) (h : Step p e q) :
    Reads (form p e.winner e.loser) 1 := by
  obtain ⟨s,a,b⟩ := e
  obtain ⟨hn,A,B,C,_,_,ht,_⟩ := h
  have hf (i) := hp.2.2 i
  have hu := hp.1
  have hv := hp.2.1
  cases s <;> simp only [orient,← List.cons_append,← List.append_assoc] at ht
  · subst p
    rw [basis_form,height_eq,Suspend.up,dn,before_last hu (hf b).1 hn,
      counts_last hv (hf a).2 hn.symm,zero_add]
    exact Reads.minus
  · subst p
    rw [basis_form,height_eq,Suspend.up,dn,counts_last hu (hf a).1 hn.symm,
      before_last hv (hf b).2 hn,neg_zero,add_zero]
    exact Reads.one

end Pairs
end Prism
end PMix.Fixed
