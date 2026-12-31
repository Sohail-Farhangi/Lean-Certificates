module

public import PCoeff.HingePlus

/-! # The pure two-label direction stays in the suspension cone -/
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

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}


theorem suffix_sign (hn : (A++[w]).Nodup) (hm : i ∈ A++[w])
    (h : ∀ m, m ≠ w → 0 ≤ x m) : 0 ≤ position (A++[w]) x i := by
  induction A with
  | nil =>
    have : i = w := by simpa using hm
    simp [position,this]
  | cons j A ih =>
    rw [List.cons_append,position]
    by_cases hh : i = j
    · simp [hh]
    have hf := (List.nodup_cons.mp hn)
    have hj : j ≠ w := fun hw ↦ hf.1 (by simp [hw])
    rw [ite_eq_right hh]
    exact add_nonneg (h _ hj) (ih hf.2 ((List.mem_cons.mp hm).resolve_left hh))

theorem in_cone (L : Loop p i w) (hi : 0 ≤ z i) (hw : z w ≤ 0) :
    select i w z ∈ cone p := by
  obtain ⟨A,ht⟩ := L.top
  obtain ⟨B,hb⟩ := L.bottom
  have hb' : p.bottom = (B ++ [w]) ++ [i] := by simp [hb]
  constructor
  · intro m
    rw [Suspend.up,ht]
    apply suffix_sign (by rw [← ht]; exact L.valid.1)
      (by rw [← ht]; exact (L.valid.2.2 m).1)
    intro o ho
    by_cases he : o = i
    · subst o; simpa [select] using hi
    simp [select,ho,he]
  intro m
  rw [dn,hb',← neg_one_mul,← position_smul]
  apply suffix_sign (by rw [← hb']; exact L.valid.2.1)
    (by rw [← hb']; exact (L.valid.2.2 m).2)
  intro o ho
  by_cases he : o = w
  · subst o; simpa [select] using hw
  simp [select,ho,he]

end Hinge

end Prism
end PMix.Fixed
