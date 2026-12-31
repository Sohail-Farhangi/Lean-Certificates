module

public import PMix.ObservationDiagonal

/-! # Identical vertical traces cannot have arbitrarily close distinct offsets -/
@[expose] public section
noncomputable section
namespace PMix.Trace
open Set MeasureTheory Filter
open scoped Topology

/-- The first sample differs from every sample on the terminal interval. -/
def Change {α : Type*} (f : ℝ → α) (a b c : ℝ) :=
  a < b ∧ b < c ∧ ∀ t ∈ Icc b c, f a ≠ f t

variable {α : Type*} {f g : ℝ → α} {a b c : ℝ}

theorem Change.no_period (h : Change f a b c) {d : ℝ} (hd : 0 < d)
    (he : ∀ x ∈ Ico a b, f x = f (x+d)) : c-b < d := by
  by_contra! hle
  have hx (m : ℕ) : a + m*d < b ∧ f a = f (a + m*d) := by
    induction m with
    | zero => simpa using h.1
    | succ m ih =>
      have hs : a + m*d ∈ Ico a b := ⟨le_add_of_nonneg_right (by positivity),ih.1⟩
      have hu := ih.2.trans (he _ hs)
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
      refine ⟨lt_of_not_ge fun hg ↦ h.2.2 _ ⟨hg,?_⟩ hu,hu⟩
      linarith [ih.1]
  obtain ⟨m,hm⟩ := exists_nat_gt ((b-a)/d)
  linarith [(div_lt_iff₀ hd).mp hm,(hx m).1]

def agrees (f g : ℝ → α) (a c d : ℝ) := ∀ t ∈ Icc a c, f t = g (t+d)

theorem Change.spacing (h : Change f a b c) {u v : ℝ} (hu : agrees f g a c u)
    (hv : agrees f g a c v) (hlt : u < v) : c-b < v-u := by
  by_contra! hh
  apply (h.no_period (sub_pos.mpr hlt) ?_).not_ge hh
  intro t ht
  have h₁ : t ∈ Icc a c := ⟨ht.1,(ht.2.trans h.2.1).le⟩
  have h₂ : t + (v-u) ∈ Icc a c := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  rw [hv t h₁,hu _ h₂,add_assoc,sub_add_cancel]

end PMix.Trace
