module

public import PMix.Dictionary

/-! # Windows on a prescribed schedule
Forbid impossible prefixes at every length, even below the cutoff for
frequency tests. These exclusions cost exactly zero. In particular a
surviving path must contain every recurring prescribed run. -/

@[expose] public section
noncomputable section
open scoped Classical
namespace PMix.Tree.Dictionary
variable {A : Type*} [Fintype A] (D : Dictionary A) (f : ℕ → Prop)
variable (bad : ℕ → List A → Prop)

def marked : Avoidance A :=
  D.law f (fun j w ↦ bad j w ∨ D.mass f w = 0)

theorem future_marked (j : ℕ) (w : List A) (l : ℕ) :
    (D.marked f bad).future j w l = (D.law f bad).future j w l := by
  induction l generalizing w with
  | zero =>
    rw [Avoidance.future, Avoidance.future]
    by_cases h : D.mass f w = 0
    · simp [marked, law, h]
    · by_cases he : bad j w <;> simp [marked, law, h, he]
  | succ l ih =>
    rw [Avoidance.future, Avoidance.future]
    exact Finset.sum_congr rfl fun _ _ ↦ ih _

theorem survivor_symbol {ω : ℕ → A} (hω : ω ∈ (D.marked f bad).survivors)
    (j : ℕ) (hj : f j) : ω j = D.period := by
  have h := hω (j+1) j (by rw [length_word]; exact Nat.lt_succ_self j)
  change ¬ (bad j (word ω (j+1)) ∨ D.mass f (word ω (j+1)) = 0) at h
  by_contra he
  apply h
  right
  simp [word, step, hj, he]

theorem recurrence {δ : ℝ} {C : ℕ} {P : ℕ → ℕ} {R : Set (ℕ × ℕ)}
    (h : Schedule.Sparse δ C P R) (m : ℕ) :
    ∃ B : ℕ, ∀ ω ∈ (D.marked (Schedule.forced Schedule.dyadic P R) bad).survivors,
      ∀ t, ∃ b, t ≤ b ∧ b + m ≤ t + B ∧ ∀ u, b ≤ u → u < b + m → ω u = D.period := by
  obtain ⟨B,hB⟩ := h.recurrence m
  refine ⟨B, fun ω hω t ↦ ?_⟩
  obtain ⟨b,hb,hb',hf⟩ := hB t
  exact ⟨b,hb,hb',fun u h₁ h₂ ↦ D.survivor_symbol _ _ hω u (hf u h₁ h₂)⟩

theorem windows_marked {C ρ E : ℝ} (hC : 0 < C) (hρ : 0 < ρ)
    (hE : 1 < E) (h : E * ρ < 1) (tests : ℕ → ℕ → List A → Prop)
    (hcond : ∀ L (w : List A) l, (D.law f (tests L)).future w.length w (l+1) ≤
      Avoidance.truncated C ρ L l * D.mass f w) :
    ∃ L : ℕ, (D.marked f (tests L)).Windows E := by
  refine Avoidance.exists_windows (fun L ↦ D.marked f (tests L)) hC hρ hE h
    (fun _ ↦ D.consistent f) (fun L w l ↦ ?_)
  rw [future_marked]
  exact hcond L w l

end PMix.Tree.Dictionary
