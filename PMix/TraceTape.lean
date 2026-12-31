module

public import PMix.TraceDeck

/-! # Recording a bounded segment as a finite list of height strips -/
@[expose] public section
noncomputable section
namespace PMix.RoofMap
open Set PMix.Trace
variable {A : Type*} (R : RoofMap A)

variable {K : Subfield ℝ} {ι α : Type*}
abbrev Tape (K : Subfield ℝ) (ι : Type*) := Finset (K × K × ι)

def window (E : Tape K ι) (t : ℝ) (z : K × K × ι) :=
  z ∈ E ∧ z.1.val + t ∈ Ico 0 z.2.1.val

open Classical in
def showTape [Nonempty α] (G : ι → ℝ → α) (E : Tape K ι) (t : ℝ) : α :=
  if h : ∃ z, window E t z then G h.choose.2.2 (h.choose.1.val+t) else Classical.arbitrary α

theorem deck_k (hr : ∀ x, R.roof x ∈ K) (x : A) (i : ℤ) :
    ((R.deck ^ i) (x,0)).2 ∈ K := by
  have h (p : A × ℝ) : (R.deck p).2 - p.2 ∈ K := by
    change (p.2 - R.roof p.1) - p.2 ∈ K
    simpa using K.neg_mem (hr p.1)
  simpa using displacement (E := R.deck) (f := Prod.snd) h (x,0) i

def record (hr : ∀ x, R.roof x ∈ K) (tag : A → ι) (x : A) (i : ℤ) : K × K × ι :=
  let p := (R.deck ^ i) (x,0)
  (⟨p.2,R.deck_k hr x i⟩,⟨R.roof p.1,hr _⟩,tag p.1)

end PMix.RoofMap
