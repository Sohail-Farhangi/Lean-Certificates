module

public import PMix.TileIndependent
public import PMix.TileHeavy

/-! # From approximate horizontal determination to near constancy on a tile -/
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


def Captured (r η : ℝ) (g : C.Points → ℂ) :=
  ∀ c : ℂ, ∃ F Z : Set C.Points, MeasurableSet F ∧ C.Layer F ∧ C.area.real Z < η ∧
    {p | ‖g p-c‖ < r} ⊆ F ∪ Z ∧ F ∩ {p | 3*r ≤ ‖g p-c‖} ⊆ Z

variable [Countable K] [IsProbabilityMeasure C.area] {r η b : ℝ} {g : C.Points → ℂ}

theorem captured_error (hz : Tuned z) (hg : IsPhase g)
    (h : Hull.Fixed C.area (action C.V) (C.voice z) g)
    (hc : C.Captured r η g) (i : Fin (n+1)) (c : ℂ) :
    C.area.real (C.tile i ∩ {p | ‖g p-c‖ < r}) *
      C.area.real (C.tile i ∩ {p | 3*r ≤ ‖g p-c‖}) < 2*η := by
  obtain ⟨F,Z,hF,hl,hu,hh,he⟩ := hc c
  have ha := C.flat_event hz h {y | 3*r ≤ ‖y-c‖}
  have hb : MeasurableSet {p | 3*r ≤ ‖g p-c‖} :=
    measurableSet_le measurable_const (hg.1.sub measurable_const).norm
  exact (C.layer_error ha hb hl hF i hh he).trans_lt (by linarith)

end PMix.Sectors.Board.Rows
