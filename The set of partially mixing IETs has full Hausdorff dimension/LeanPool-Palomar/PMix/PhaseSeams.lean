module

public import PMix.PhaseVoice
public import PMix.AccessBand
public import PMix.HullCocycle

/-! # The probability of nontrivial phase at a short time -/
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


variable [Countable K] [IsProbabilityMeasure C.area] {δ ε : ℝ}

theorem forward_seams (hz : Tuned z) (hr : ∀ i, δ ≤ B.r i) (he : 0 < ε)
    (ht : 0 ≤ t) (hu : t ≤ ε*δ) : C.area.real (seams (C.voice z t)) ≤ ε := by
  refine (measureReal_mono ?_).trans (C.small_loss hr he ht hu)
  intro p hp
  change B.r (C.label p) ≤ C.ht p + t
  by_contra! hn
  apply hp
  rw [voice,C.tally_flat _ ⟨add_nonneg (C.ht_in p).1 ht,hn⟩,hz.zero]

theorem short_seams (hz : Tuned z) (hr : ∀ i, δ ≤ B.r i) (he : 0 < ε)
    (hu : |t| ≤ ε*δ) : C.area.real (seams (C.voice z t)) ≤ ε := by
  rcases le_total 0 t with ht|ht
  · exact C.forward_seams hz hr he ht ((le_abs_self _).trans hu)
  have hh := (C.voiced hz).unit (-t)
  refine (measureReal_mono (s₂:=C.V.move t ⁻¹' seams (C.voice z (-t))) ?_).trans ?_
  · intro p hp h
    have h' : C.voice z (-t) (C.V.move t p) = 1 := h
    have ha := (C.voiced hz).add t (-t) p
    rw [add_neg_cancel,(C.voiced hz).zero,h',mul_one] at ha
    exact hp ha.symm
  rw [(C.v_area t).measureReal_preimage (mseams hh).nullMeasurableSet]
  exact C.forward_seams hz hr he (neg_nonneg.mpr ht) ((neg_le_abs _).trans hu)

end PMix.Sectors.Board.Rows
