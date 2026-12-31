module

public import PCoeff.ThreadMark

/-! # Testing whether a last block occurs inside a single orbit -/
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


theorem length_eq (A : List (Fin k)) (C : Fin k → List Bool) :
    ((A.flatMap C).length : ℝ) = spanLen A (size C) := by
  induction A with
  | nil => simp [spanLen]
  | cons i A ih =>
    rw [List.flatMap_cons,List.length_append,Nat.cast_add,ih]
    rfl

theorem length_same (hp : p.Valid) (C : Fin k → List Bool) :
    (p.top.flatMap C).length = (p.bottom.flatMap C).length := by
  apply Nat.cast_injective (R:=ℝ)
  rw [length_eq,length_eq,spanLen_full hp.1 (fun i ↦ (hp.2.2 i).1),
    spanLen_full hp.2.1 (fun i ↦ (hp.2.2 i).2)]

theorem mark_agree (hp : p.Valid) (ht : Tail p.top C w) (hb : Tail p.bottom C w)
    (b : Bool) : Agree p (mark C w b) := by
  obtain ⟨n,hn⟩ := mark_tail ht hp.1 b
  obtain ⟨m,hm⟩ := mark_tail hb hp.2.1 b
  have he := length_same hp (mark C w b)
  simp only [hn,hm,List.length_append,List.length_replicate,add_left_inj] at he
  rw [Agree,hn,hm,he]

theorem mono (hp : p.Valid) (ht : Tail p.top C w) (hb : Tail p.bottom C w)
    (b : Bool) (h : Solid p (count b C)) (hn : count b C w ≠ 0) :
    count b C = count b C w • Pi.single w 1 := by
  have hh := h (mark C w b) (mark_size ..) (mark_agree hp ht hb b)
  rw [mark_count] at hh
  rcases hh with he|he
  · exact (hn (by simpa using congrFun he w)).elim
  exact he.symm

end Thread

end Hinge

end Prism
end PMix.Fixed
