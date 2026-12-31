module

public import PCoeff.MixedScreen

/-! # The pathwise tests on every sparse interval -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Window.Mixed

open PMix.Tree PMix.Wedge Matrix
open scoped Matrix
variable {k : ℕ} {ι η : Type*} [Fintype ι] [Fintype η] {P : Trials ι} {A : ι → Square k} {δ : ℝ}

variable (D : Dictionary ι) (g : ι → η) (S : ℕ → Option η) {M : η → Square k} {h : Row k}


variable {ω : ℕ → ι} {T : Settings M}

def SparseHits (T : Settings M) (h : Row k) (S : ℕ → Option η) (y : ℕ → η) :=
  ∀ᶠ n : ℕ in atTop, ∀ b, sparse S T.a b n →
    (∀ t ∈ band T.B (height M h y b),
      T.a*n < ((hits (height M h y) T.η t b n).card:ℝ)) ∧
    (b = 0 → ∀ t ∈ initialBand T.a n,
      T.a*n < ((hits (height M h y) T.η t 0 n).card:ℝ))

omit [Fintype ι] [Fintype η] in
theorem checks (hω : Avoids (checked g S T.a (check T h)) ω) :
    SparseHits T h S (read g S ω) := by
  filter_upwards [hω] with n hn b hb
  have ht := hn b
  rw [checked,length_word,read_prefix,read_segment] at ht
  constructor
  · intro t hv
    rw [hits_eq]
    exact lt_of_not_ge fun he ↦ ht ⟨hb,.inr ⟨t,hv,he⟩⟩
  rintro rfl t hv
  rw [hits_eq,show height M h (read g S ω) 0 = h by simp [height,word,multiply]]
  exact lt_of_not_ge fun he ↦ ht ⟨hb,.inl ⟨t,hv,he⟩⟩

end PMix.Window.Mixed
