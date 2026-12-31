module

public import PCoeff.PlantLetters
public import PCoeff.PlantSum

/-! # The expansion from input choices to individual returns is measurable -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

open Real Pressure PMix.Tree
open scoped Classical
namespace Plant
variable {α ι : Type} [Fintype ι] {G : Gauge α} {p ε : ℝ} {n : ℕ}

open Site Charts
variable (F : Free G p ι) (S : ℕ → Option (Bundle α))


def expand (ω : ℕ → ι) := letters (sites F S) (choices F S ω)

variable [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace α]

theorem expand_meas : Measurable (expand F S) := by
  apply Measurable.of_eval
  intro j
  let L := sites F S
  let n := j + 1
  have hj : j < depth (initial L n) (List.finRange n) := by
    apply lt_of_lt_of_le (Nat.lt_succ_self j)
    simpa only [List.length_finRange] using steps (initial L n) (List.finRange n)
  let f : (Fin n → ι) → α := fun v ↦ beginWord L n (assignFin F S v) ⟨j,hj⟩
  have hf : Measurable f := measurable_of_countable f
  have he : (fun ω ↦ expand F S ω j) = f ∘ (fun ω : ℕ → ι ↦ fun i : Fin n ↦ ω i) := by
    funext ω
    have hm := chain_eq L (choices F S ω) n
    unfold expand letters
    change (chain L (choices F S ω) n)[j]'_ = beginWord L n
      (restriction L n (choices F S ω)) ⟨j,hj⟩
    simp only [← hm,List.getElem_ofFn]
  rw [he]
  exact hf.comp (Measurable.of_eval fun i ↦ measurable_pi_apply _)

end Plant


end Radial

end PMix.Fixed
