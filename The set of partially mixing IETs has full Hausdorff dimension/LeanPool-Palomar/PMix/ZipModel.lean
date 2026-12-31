module

public import PMix.ZipDraw
public import PMix.ZipReturn

/-! # A realization with a positive crossing margin -/
@[expose] public section
noncomputable section
namespace PMix.Zip
open PMix.Rauzy PMix.Sectors PMix.Reversal Set
open scoped Fin.CommRing

variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n] {B : Board e n}
    {X : Type*} {P : ℝ → ℝ → X} {H : Motion X} {d : ℝ}

structure Model (B : Board e n) (H : Motion X) (P : ℝ → ℝ → X) (d : ℝ) : Prop where
  pos : 0 < d
  small : d ≤ e
  over : Over B P
  edges : Edges B H P d
  along : ∀ i u s t, u ∈ Ico 0 (B.w i) → u+s ∈ Ico 0 (B.w i) →
    t ∈ Ico 0 (B.r i) →
    H.move s (P (B.L i + u) t) = P (B.L i + (u+s)) t

theorem Chart.model (C : B.Rows) (hd : 0 < d) (hs : d ≤ e)
    (h : Chart H P d (reversal n) B.w (inc n B.a)) : Model B H P d := by
  obtain ⟨hl,hr⟩ := positions C
  obtain ⟨_,_,_,ho,ha,ht,hb⟩ := h
  rw [hl,hr,roof_inc B.vert] at ho
  rw [hl,roof_inc B.vert] at ha
  have he : Ends B H P d := by
    constructor
    · intro i t h
      rw [← hl]
      apply ht
      rw [left_inc B.vert.zero]
      exact h
    intro i t h
    rw [← hr]
    apply hb
    rw [right_inc B.vert.zero]
    exact h
  exact ⟨hd,hs,ho,he.edges ho C hs,ha⟩

end PMix.Zip
