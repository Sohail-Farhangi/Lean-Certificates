module

public import PMix.PhaseTally

/-! # Evaluation of a character along a vertical orbit -/
@[expose] public section
noncomputable section
namespace PMix.Sectors.Board.Rows
open Set MeasureTheory Filter
open scoped Topology
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n] {B : Board e n}
    (C : B.Rows) {ν : Measure C.Points}

open PMix.Twist PMix.Variation PMix.Zip Period
open scoped Classical Matrix
variable {z w : Book (n+1)} {p : C.Points} {s t : ℝ}


def voice (z : Book (n+1)) (t : ℝ) (p : C.Points) := z (C.tallyAt t p)

theorem mvoice (z : Book (n+1)) (t : ℝ) : Measurable (C.voice z t) :=
  (measurable_of_countable z).comp (C.mtally t)

theorem voiced (hz : Tuned z) : Cocycle C.V (C.voice z) where
  unit t := ⟨C.mvoice _ _, fun _ ↦ hz.unit _⟩
  zero p := by rw [voice,C.tally_zero,hz.zero]
  add s t p := by simp only [voice,C.tally_add,hz.add]

theorem voice_near (t : ℝ) (p : C.Points) :
    ∀ᶠ s in 𝓝[≥] t, C.tallyAt s p = C.tallyAt t p := by
  let q := C.V.move t p
  have hh := (C.ht_in q).2
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show t < B.r (C.label q) - C.ht q + t by linarith))] with s hs h'
  have he : C.ht q + (s-t) ∈ Ico 0 (B.r (C.label q)) :=
    ⟨add_nonneg (C.ht_in q).1 (sub_nonneg.mpr hs),by linarith⟩
  have h := C.tally_add t (s-t) p
  rw [show t+(s-t) = s by ring, C.tally_flat (C.V.move t p) he,add_zero] at h
  exact h

end PMix.Sectors.Board.Rows
