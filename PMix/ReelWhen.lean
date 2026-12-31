module

public import PMix.ReelClock

/-! # Conjugated times depend only on the frozen history -/
@[expose] public section
noncomputable section
namespace PMix.Reversal.Atlas
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.L.m} {δ : ℝ} {D : Settings U.family.A}

open MeasureTheory PMix.Zip
open PMix.Slicing
open PMix.Components PMix.Variation PMix.Observation ProbabilityTheory
open scoped ProbabilityTheory


namespace Reel
open PMix.Sectors
variable {Y : Type*} [MeasurableSpace Y] {A : U.Admitted ω D δ} (B : Reel A Y)

theorem pulse_time (i : ℤ × ℚ) (y : Y) :
    ∃ s : ℝ, (i.1 = 0 → s = i.2) ∧
      ∀ x : B.Space, B.key x = y → B.switch i x = B.pulse s x := by
  by_cases hi : i.1 = 0
  · refine ⟨i.2,fun _ ↦ rfl,fun x _ ↦ ?_⟩
    simp only [switch,hi,neg_zero,B.lzero,Function.comp_id,Function.id_comp]
  let z := B.atKey y ((A.Frame (B.state y)).decode 0)
  obtain ⟨s,hs⟩ := B.pulse_lift (B.level i.1 z) i.2 (-i.1)
  refine ⟨s,fun h ↦ (hi h).elim,fun x hx ↦ ?_⟩
  have h := hs (B.level i.1 x) (B.shifted_key (show B.key x = B.key z from hx) _)
  rw [B.inverse_level] at h
  exact h

def whenAt (i : ℤ × ℚ) (x : B.Space) := (B.pulse_time i (B.key x)).choose

theorem pulse_real (i : ℤ × ℚ) (x : B.Space) :
    B.switch i x = B.pulse (B.whenAt i x) x :=
  (B.pulse_time i (B.key x)).choose_spec.2 _ rfl

end Reel
end PMix.Reversal.Atlas
