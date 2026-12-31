module

public import PCoeff.DeckRead
public import PCoeff.LocalLaws

/-! # Cylinder estimates in either chronological direction -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Deck
open PMix.Tree PMix.Fixed.Pressure PMix.Fixed.Radial.Plant Real
open scoped Classical
variable {α ι η : Type} [Fintype ι] [Fintype η] {n m : ℕ} {G : Gauge α} {C R ρ : ℝ}

open LocalTest
variable [MeasurableSpace ι] {P : Dictionary ι} {μ : Measure (ℕ → ι)}

theorem read_length (b : Bool) (w : List α) : (readWord b w).length = w.length := by
  cases b <;> simp [readWord]

theorem read_read (b : Bool) (w : List α) : readWord b (readWord b w) = w := by
  cases b <;> simp [readWord]

theorem price_read (h : Budget P μ) (b : Bool) (w : List ι) :
    μ.real (cyl (readWord b w)) ≤ exp w.length * (w.map P.free).prod := by
  have he : ((readWord b w).map P.free).prod = (w.map P.free).prod := by
    cases b <;> simp [readWord,List.map_reverse]
  have hs := h (readWord b w)
  rw [read_length,he] at hs
  have hw : 0 ≤ (w.map P.free).prod := by
    refine List.prod_nonneg ?_
    intro i hi
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hi
    exact (P.pos _).le
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hs).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

omit [Fintype ι] [MeasurableSpace ι] in
theorem cyl_read (b : Bool) (ω : ℕ → ι) (m : ℕ) :
    ω ∈ cyl (readWord b (readWord b (word ω m))) := by
  rw [read_read]
  exact show word ω (word ω m).length = _ by rw [length_word]

end Deck

end PMix.Fixed
