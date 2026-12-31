module

public import PCoeff.ThreadFace

/-! # A single loss constant before choosing packet length or drift -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Thread
open PMix.Tree PMix.Window Radial Radial.Plant LocalTest PMix.Rauzy PMix.Marker
open Return Suspend Tape Pressure Deck
variable {k : ℕ} {r : Rows (Fin k)} {A J : List (Arrow (Fin k))}
  (C : Cut r A J) (hs : Standard r) (hc : Clean (A++J)) {a : ℝ} (M : Margin r A J a)
  {Y : ℤ → Bundle (Gaps r A J)} {ι η : Type} {i : ℤ} {b : Bool}

open Real

def loss (K ρ : ℝ) : ℝ :=
  let z (b : Bool) := Pack.tax K / ((face C hs hc M b).a * (ρ/4))
  max (z false) (z true)

theorem loss_pos {K ρ : ℝ} (hK : 0 < K) (hp : 0 < ρ) : 0 < loss C hs hc M K ρ := by
  have := (face C hs hc M false).positive
  have := log_pos (by norm_num : (1:ℝ) < 2)
  apply lt_of_lt_of_le _ (le_max_left _ _)
  unfold Pack.tax
  positivity

theorem loss_le {K ρ : ℝ} (hp : 0 < ρ) {n : ℕ} (hn : 0 < n) (b : Bool) :
    Pack.tax K ≤ loss C hs hc M K ρ / n * Pack.speed ρ n (face C hs hc M b) := by
  have ha := (face C hs hc M b).positive
  have he : Pack.tax K / ((face C hs hc M b).a * (ρ/4)) ≤ loss C hs hc M K ρ := by
    cases b
    · exact le_max_left _ _
    · exact le_max_right _ _
  apply ((div_le_iff₀ (by positivity)).mp he).trans_eq
  unfold Pack.speed
  field_simp

end Thread

end PMix.Fixed
