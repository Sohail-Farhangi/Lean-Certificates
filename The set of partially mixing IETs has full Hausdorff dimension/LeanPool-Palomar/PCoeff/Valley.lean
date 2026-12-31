module

public import PCoeff.SuffixRotate
public import PCoeff.NoCommon

/-! # Minimizing the two opposing prefix lengths -/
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


def witness (r : Rows (Fin k)) (n : ℕ) :=
  ∃ p s a b A B V W, Reach r p ∧ Frame p s a b A B V W ∧ A.length+B.length = n

theorem witness_exists (hk : 2 ≤ k) (hr : r.Valid) (hs : ¬split r) :
    ∃ n, witness r n := by
  have : NeZero k := ⟨by omega⟩
  obtain ⟨a,b,A,B,ht,hb⟩ := ends_exist hr
  have ha := different hk hr hs ht hb
  have hm : b ∈ A := by simpa [ht,ha.symm] using (hr.2.2 b).1
  have hn : a ∈ B := by simpa [hb,ha] using (hr.2.2 a).2
  obtain ⟨U,V,rfl⟩ := List.append_of_mem hm
  obtain ⟨T,W,rfl⟩ := List.append_of_mem hn
  refine ⟨_,r,.top,a,b,U,T,V,W,reach_self _,?_,rfl⟩
  unfold Frame
  cases r
  simp only [orient,Rows.mk.injEq] at *
  exact ⟨by simpa using ht,by simpa using hb⟩

theorem reach_more (h : Reach r p) (g : Reach p q) : Reach r q := by
  obtain ⟨_,h⟩ := h
  obtain ⟨_,g⟩ := g
  exact ⟨_,h.append g⟩

end Order

end PMix.Fixed
