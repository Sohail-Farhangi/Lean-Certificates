module

public import PCoeff.SplitMove

/-! # An arbitrary exposed suffix label can be placed last -/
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


def Frame (p : Rows (Fin k)) (s : Side) (a b : Fin k)
    (A B V W : List (Fin k)) :=
  p = orient s (A ++ b :: (V ++ [a])) (B ++ a :: (W ++ [b]))

def switch : Side → Side
  | .top => .bottom
  | .bottom => .top

theorem Frame.swap (h : Frame p s a b A B V W) : Frame p (switch s) b a B A W V := by
  unfold Frame at *
  cases s <;> exact h

theorem rotate (hp : p.Valid)
    (ht : p = orient s (A++[a]) (B++a::W)) (hi : i ∈ W) :
    ∃ q L, Reach p q ∧ q = orient s (A++[a]) (B++a::(L++[i])) := by
  have hn := (hp.losing s).1
  rw [ht,losing_orient] at hn
  have hb : a ∉ B := fun h ↦ hn.disjoint h List.mem_cons_self
  have hW := (List.nodup_cons.mp (List.nodup_append'.mp hn).2.1).1
  obtain ⟨U,V,rfl⟩ := List.append_of_mem hi
  have hu : a ∉ U++[i] := by
    simpa only [List.mem_append,List.mem_singleton,not_or] using
      (show a ∉ U ∧ a ≠ i by simp at hW; tauto)
  have hv : a ∉ V.reverse := by simp at hW ⊢; tauto
  have h := walk_run s a A B (U++[i]) V.reverse hb hu hv
  refine ⟨_,V++U,⟨arrows s a V.reverse,?_⟩,rfl⟩
  rw [ht]
  simpa only [List.reverse_reverse,List.append_assoc,List.singleton_append] using h

end Order

end PMix.Fixed
