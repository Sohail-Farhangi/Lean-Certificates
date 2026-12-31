module

public import PCoeff.MistTerminal
public import PCoeff.HingeLoop

/-! # Short subprefixes at a one-letter terminal suffix -/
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

variable {m n : Fin k}

variable {R : ℝ}


theorem head_null (hh : headMass G A x i d = 0) (ht : t ≤ d) :
    headMass G A x i t = 0 := by
  apply le_antisymm _ measureReal_nonneg
  rw [← hh]
  apply measureReal_mono
  · exact fun _ ha ↦ ⟨ha.1,ha.2.1,lt_of_lt_of_le ha.2.2 (add_le_add_right ht _)⟩
  apply measure_ne_top_of_subset _ (piece_finite G i A x)
  exact fun _ ha ↦ ⟨ha.1,ha.2.1⟩

theorem loop_heads (L : Loop p i w) (hx : ∀ m, 0 < x m) (hl : x i ≤ x w)
    (ht : t ∈ Icc 0 (x i)) (j : Fin k) :
    headMass (cell p w x) p.top x j t = (if j = w then t else 0) ∧
    headMass (cell p w x) p.bottom x j t = (if j = i then t else 0) := by
  obtain ⟨B,hb⟩ := L.bottom
  have h : End p w B [i] := ⟨L.valid,L.top,hb⟩
  have hi : spanLen [i] x = x i := by simp [spanLen]
  constructor
  · split
    next he =>
      subst j
      rw [head_full (G:=cell p w x) (Set.Subset.refl _) (hx w) ht.1,
        min_eq_right (ht.2.trans hl)]
    next he => exact head_void (h.top_tip hx he) _
  split
  next he =>
    subst j
    rw [head_full (h.late hx List.mem_cons_self (hi.le.trans hl)) (hx i) ht.1,
      min_eq_right ht.2]
  next he =>
    apply head_null _ ht.2
    simpa [hi,he] using h.head_bot hx (hi.le.trans hl) j

end Strand

end Hinge

end Prism
end PMix.Fixed
