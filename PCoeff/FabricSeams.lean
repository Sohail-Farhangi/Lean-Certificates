module

public import PCoeff.FabricFault
public import PCoeff.FabricGates
public import PMix.PhaseSeams

/-! # Small-time phase errors are confined to thin boundary strips -/
@[expose] public section
noncomputable section

section
namespace PMix.Fixed.Fabric.Sheet
open PMix.Sectors PMix.Rauzy
open Set MeasureTheory Filter
open scoped Topology
variable {n : ℕ} (C : Sheet (n+1)) {ν : Measure C.Points}

open PMix.Twist PMix.Variation PMix.Zip Period
open scoped Classical Matrix
variable {z w : Book (n+1)} {p : C.Points} {s t : ℝ}


variable [IsProbabilityMeasure C.area] {δ ε : ℝ}

theorem forward_seams (hz : C.Sings z) (hr : ∀ i, δ ≤ C.r i) (he : 0 < ε)
    (ht : 0 ≤ t) (hu : t ≤ ε*δ) : C.area.real (seams (C.voice z t)) ≤ ε := by
  refine (measureReal_mono ?_).trans (C.small_loss hr he ht hu)
  intro p hp
  change C.r (C.label p) ≤ C.ht p + t
  by_contra! hn
  apply hp
  rw [voice,C.tally_flat hz _ ⟨add_nonneg (C.ht_in p).1 ht,hn⟩]

theorem short_seams (hz : C.Sings z) (hr : ∀ i, δ ≤ C.r i) (he : 0 < ε)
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


end PMix.Fixed.Fabric.Sheet
end
