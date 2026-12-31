module

public import PCoeff.MixedReady

/-! # Coding free draws and prescribed symbols on the same finite alphabet -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Window.Mixed

open PMix.Tree PMix.Wedge Matrix
open scoped Matrix
variable {k : ℕ} {ι η : Type*} [Fintype ι] [Fintype η] {P : Trials ι} {A : ι → Square k} {δ : ℝ}

variable (D : Dictionary ι) (g : ι → η) (S : ℕ → Option η) {M : η → Square k} {h : Row k}


def fill (g : ι → η) (S : ℕ → Option η) (b : ℕ) (i : ι) := (S b).getD (g i)

def read (g : ι → η) (S : ℕ → Option η) (ω : ℕ → ι) (j : ℕ) := fill g S j (ω j)

def run : Schedule (image D.iid (fun _ ↦ g)) where
  draw := image D.iid (fill g S)
  forced n := S n ≠ none
  free n hn := by
    have he : S n = none := not_not.mp hn
    funext t
    have hh : fill g S n = g := by funext i; simp [fill,he]
    classical
    exact congrArg (fun a : ι → η ↦ ∑ i, if a i = t then D.iid.prob n i else 0) hh

omit [Fintype ι] [Fintype η] in
theorem recode_append (f : ℕ → ι → η) (b : ℕ) (w v : List ι) :
    recode f b (w++v) = recode f b w ++ recode f (b+w.length) v := by
  induction w generalizing b with
  | nil => simp [recode]
  | cons i w ih => simp [recode,ih,Nat.add_left_comm,Nat.add_comm]

omit [Fintype ι] [Fintype η] in
theorem read_segment (ω : ℕ → ι) (b n : ℕ) :
    recode (fill g S) b (segment ω b n) = segment (read g S ω) b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [segment_add,segment_add (read g S ω),recode_append,seg_len,ih]
    rfl

omit [Fintype ι] [Fintype η] in
theorem read_prefix (ω : ℕ → ι) (b : ℕ) :
    recode (fill g S) 0 (word ω b) = word (read g S ω) b := by
  simpa [segment] using read_segment g S ω 0 b

end PMix.Window.Mixed
