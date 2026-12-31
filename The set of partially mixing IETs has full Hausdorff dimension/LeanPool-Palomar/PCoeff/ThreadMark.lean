module

public import PCoeff.ThreadTail

/-! # Coloring a common last block separately -/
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

variable {v : Fin k → ℝ}

namespace Thread
variable {e : Arrow (Fin k)} {C D : Fin k → List Bool} {y : Fin k → ℝ} {σ : Side}


def mark (C : Fin k → List Bool) (w : Fin k) (b : Bool) (i : Fin k) :=
  List.replicate ((C i).count b) (decide (i = w))

theorem mark_size (C : Fin k → List Bool) (w : Fin k) (b : Bool) :
    size (mark C w b) = count b C := by
  funext j; simp [mark,size,count]

theorem mark_count (C : Fin k → List Bool) (w : Fin k) (b : Bool) :
    count true (mark C w b) = (count b C w) • Pi.single w 1 := by
  funext i
  by_cases hi : i = w
  · subst i; simp [mark,count]
  simp [mark,count,hi,List.count_replicate]

theorem mark_left (h : w ∉ A) (C : Fin k → List Bool) (b : Bool) :
    A.flatMap (mark C w b) = List.replicate ((A.flatMap C).count b) false := by
  induction A with
  | nil => simp
  | cons i A ih =>
    rw [List.mem_cons,not_or] at h
    simp only [List.flatMap_cons,ih h.2,List.count_append,List.replicate_add]
    rw [mark,decide_eq_false (Ne.symm h.1)]

theorem mark_tail (h : Tail A C w) (hn : A.Nodup) (b : Bool) :
    ∃ n, A.flatMap (mark C w b) = List.replicate n false ++ mark C w b w := by
  obtain ⟨L,V,rfl,hV⟩ := h
  have hw : w ∉ L := fun h ↦ hn.disjoint h List.mem_cons_self
  have hv : V.flatMap (mark C w b) = [] := List.flatMap_eq_nil_iff.mpr
    (fun i hi ↦ by simp [mark,hV i hi])
  exact ⟨_,by rw [List.flatMap_append,List.flatMap_cons,hv,List.append_nil,mark_left hw]⟩

end Thread

end Hinge

end Prism
end PMix.Fixed
