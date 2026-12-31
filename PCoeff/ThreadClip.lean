module

public import PCoeff.ThreadPatch

/-! # Chronological lists of bundles from either side of a junction -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Thread
open PMix.Tree PMix.Window Radial.Plant LocalTest
variable {α ι : Type} {f : ι → Bundle α} {Y : ℤ → Bundle α}
  {ω : ℕ → ι} {i : ℤ} {m : ℕ} {b : Bool}

def clip (Y : ℤ → Bundle α) (i : ℤ) (m : ℕ) := word (fun j ↦ Y (i+j)) m

theorem clip_add (Y : ℤ → Bundle α) (i : ℤ) (m n : ℕ) :
    clip Y i (m+n) = clip Y i m ++ clip Y (i+m) n := by
  unfold clip
  rw [word_add]
  simp [Window.segment,add_assoc]

def startAt (b : Bool) (i : ℤ) (j m : ℕ) := if b then i-j-m else i+j

theorem Along.clip_read (h : Along Y f i b ω) (j m : ℕ) :
    clip Y (startAt b i j m) m = (readWord b (Window.segment ω j m)).map f := by
  cases b
  · change clip Y (i+j) m = (Window.segment ω j m).map f
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [clip_add,ih,segment_add,List.map_append]
      have he : Y (i+j+m) = f (ω (j+m)) := by
        simpa [index,add_assoc] using h (j+m)
      simp [clip,Window.segment,word,he]
  · change clip Y (i-j-m) m = (Window.segment ω j m).reverse.map f
    induction m with
    | zero => rfl
    | succ m ih =>
      have he := clip_add Y (i-j-((m+1:ℕ):ℤ)) 1 m
      have hs : Y (i-j-((m+1:ℕ):ℤ)) = f (ω (j+m)) := by
        convert h (j+m) using 2
        simp only [index,ite_true]
        omega
      rw [Nat.add_comm 1 m,show i-j-((m+1:ℕ):ℤ)+((1:ℕ):ℤ) = i-j-m by omega,ih] at he
      rw [he,segment_add,List.reverse_append,List.map_append]
      simp [clip,Window.segment,word]
      exact hs

end Thread

end PMix.Fixed
