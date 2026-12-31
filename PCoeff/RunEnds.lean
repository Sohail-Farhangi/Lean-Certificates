module

public import PCoeff.Spin

/-! # Arbitrarily long constant runs and their end letters -/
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

variable {s : Side}


theorem Spin.long (h : Spin p s) (N : ℕ) :
    ∃ l n, N ≤ n ∧ Walk p l p ∧ List.map Arrow.side l = List.replicate n s := by
  obtain ⟨v,m,hm,hv,he⟩ := h
  induction N with
  | zero => exact ⟨[],0,le_rfl,Walk.nil _,rfl⟩
  | succ N ih =>
    obtain ⟨w,n,hn,hw,hh⟩ := ih
    refine ⟨w++v,n+m,by omega,hw.append hv,?_⟩
    rw [List.map_append,hh,he,List.replicate_add]

theorem Spin.bookend (h : Spin p s) :
    ∃ l t, Walk p l p ∧ List.map Arrow.side l = s::t ∧ List.map Arrow.side l = t++[s] := by
  obtain ⟨l,_|n,h,hl,he⟩ := h
  · omega
  refine ⟨l,List.replicate n s,hl,by rw [he,List.replicate_succ],?_⟩
  rw [he,List.replicate_add]
  rfl

end Order

end PMix.Fixed
