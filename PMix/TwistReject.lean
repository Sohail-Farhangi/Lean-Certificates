module

public import PMix.TwistFar

/-! # Exclusion of nonzero twisted sections on a component -/
@[expose] public section
noncomputable section
namespace PMix.Sectors.Board.Rows
open Set MeasureTheory Filter
open scoped Topology
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n] {B : Board e n}
    (C : B.Rows) {ν : Measure C.Pair}

open PMix.Twist PMix.Variation PMix.Zip Period
open scoped Classical Matrix
variable {z w : Book (n+1)} {p : C.Points} {s t : ℝ}

open PMix.Components


def Rejects (ν : Measure C.Pair) (π : Measure (Book (n+1))) :=
  ∀ᵐ z ∂π, ∀ f : C.Pair → ℂ, Measurable f → C.Transfers ν z f → ∀ᵐ p ∂ν, f p = 0

theorem rejects_of_gap [IsProbabilityMeasure ν] (hm : ∀ t, MeasurePreserving (C.V.together.move t) ν ν)
    (he : ErgodicLaw (action C.V.together) ν)
    {π : Measure (Book (n+1))} (hz : ∀ᵐ z ∂π, Tuned z) {d : ℝ} (hd : 0 < d)
    (h : ∀ᵐ z ∂π, ∀ᵐ w ∂π, ¬ Good ν (C.voice (quotient z w)) d) :
    C.Rejects ν π := by
  have := C.std
  have : Fact ((1 : ENNReal) ≠ ⊤) := ⟨ENNReal.one_ne_top⟩
  have : SecondCountableTopology (Lp ℂ 1 ν) := inferInstance
  let E (z : Book (n+1)) (u : Lp ℂ 1 ν) :=
    ∃ (f : C.Pair → ℂ) (hf : IsPhase f), C.Transfers ν z f ∧ (hf.int (m:=ν)).toL1 f = u
  have hs : ∀ᵐ z ∂π, ∀ u, ¬ E z u := by
    apply sparse_fibres E (half_pos hd)
    filter_upwards [h,hz] with z hh h₁
    filter_upwards [hh,hz] with w hn h₂
    rintro _ _ ⟨f,hf,hi,rfl⟩ ⟨g,hg,hj,rfl⟩
    exact C.transfers_far hm h₁ h₂ hf hg hi hj hn
  filter_upwards [hs,hz] with z h₀ ht
  intro f hf hi
  by_contra hn
  obtain ⟨g,hg,hg'⟩ := Hull.unit_fixed (C.rat_erg hm he)
    (fun q : ℚ ↦ hm q) (fun q ↦ C.beat_one ht q) hf hi hn
  exact h₀ _ ⟨g,hg,hg',rfl⟩

end PMix.Sectors.Board.Rows
