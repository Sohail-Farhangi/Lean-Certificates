module

public import PCoeff.MistWhole

/-! # Positions of early mass at a final negative pole -/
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

namespace Strand
open Mosaic Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}


theorem End.head_top (h : End p w B C) (hx : ∀ m, 0 < x m)
    (hl : spanLen C x ≤ x w) (i : Fin k) :
    headMass (cell p w x) p.top x i (spanLen C x) = if i = w then spanLen C x else 0 := by
  split
  next hi =>
    subst i
    rw [head_full (G:=cell p w x) (Set.Subset.refl _) (hx w) (spanLen_nonneg C hx),
      min_eq_right hl]
  next hi => exact head_void (h.top_tip hx hi) _

theorem End.head_bot (h : End p w B C) (hx : ∀ m, 0 < x m)
    (hl : spanLen C x ≤ x w) (i : Fin k) :
    headMass (cell p w x) p.bottom x i (spanLen C x) = if i ∈ C then x i else 0 := by
  have hn := h.valid.2.1
  rw [h.bottom] at hn
  split
  next hi =>
    have hm : x i ≤ spanLen C x := by
      rw [spanLen,← List.sum_toFinset x (List.nodup_cons.mp (List.nodup_append.mp hn).2.1).2]
      exact Finset.single_le_sum (f:=x) (fun j _ ↦ (hx j).le) (List.mem_toFinset.mpr hi)
    rw [head_full (h.late hx hi hl) (hx i) (spanLen_nonneg C hx),min_eq_left hm]
  next hi =>
    have ht := (h.valid.2.2 i).2
    have hj := h.jump x
    rw [Rows.jump] at hj
    rw [h.bottom,List.mem_append,List.mem_cons] at ht
    rcases ht with hu|hu|hu
    · refine head_void ((h.bot_tip hx hu).trans ?_) _
      linarith only [hj,spanLen_nonneg C hx]
    · subst i
      have hh : cell p w x ∩ frontPart p.bottom x w (spanLen C x) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro t ht
        have h₁ : position p.top x w ≤ t := ht.1.1
        have h₂ : t < position p.bottom x w + spanLen C x := ht.2.2
        linarith
      rw [headMass,share,hh,measureReal_empty]
    exact False.elim (hi hu)

end Strand

end Hinge

end Prism
end PMix.Fixed
