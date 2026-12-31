module

public import PMix.RareTest

/-! # Pathwise consequence of exponentially rare obstructions -/
@[expose] public section
noncomputable section
open PMix.Tree Filter
namespace PMix.Window

variable {ι : Type*}

def segment (ω : ℕ → ι) (b n : ℕ) := word (fun j ↦ ω (b+j)) n

@[simp] theorem seg_len (ω : ℕ → ι) (b n : ℕ) : (segment ω b n).length = n :=
  length_word ..

theorem word_add (ω : ℕ → ι) (b n : ℕ) :
    word ω (b+n) = word ω b ++ segment ω b n := by
  induction n with
  | zero => simp [segment,word]
  | succ n ih =>
    rw [Nat.add_succ,word,ih,List.append_assoc]
    rfl

theorem segment_add (ω : ℕ → ι) (b n m : ℕ) :
    segment ω b (n+m) = segment ω b n ++ segment ω (b+n) m := by
  simp only [segment,word_add (fun j ↦ ω (b+j)) n m]
  simp [Nat.add_assoc]

def Avoids (E : List ι → ℕ → List ι → Prop) (ω : ℕ → ι) :=
  ∀ᶠ n : ℕ in atTop, ∀ b : ℕ, ¬ E (word ω b) n (segment ω b n)

theorem RareTest.survivor [Fintype ι] {P : Dictionary ι} {E : List ι → ℕ → List ι → Prop}
    (h : RareTest P E) :
    ∃ T : Tests P (fun _ ↦ False), ∀ L : ℕ,
    ∀ ω ∈ (P.marked (fun _ ↦ False) (T.bad L)).survivors, Avoids E ω := by
  obtain ⟨T,N,hT⟩ := h.tests
  refine ⟨T,?_⟩
  intro L ω hω
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop (L+1)] with n hn hL
  intro b he
  have hu := hω (b+n) b (by rw [length_word]; omega)
  apply hu
  left
  rw [hT,word_add]
  have hs := after_append E N L (word ω b) (segment ω b n)
  rw [length_word,seg_len] at hs
  exact hs.mpr ⟨hn,hL,he⟩

end PMix.Window
