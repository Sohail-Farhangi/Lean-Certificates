module

public import PCoeff.Agreement
public import PCoeff.Exchange

/-! # Prefix mass in a finite product -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Radial
open scoped Classical
variable {ι : Type*} [Fintype ι] {P : Law ι} {L : ℝ}

namespace Independent
variable [DecidableEq ι] {σ : ι → Type*} [∀ i, Fintype (σ i)] (R : ∀ i, Law (σ i))


variable (s : Finset ι)

omit [Fintype ι] [∀ i, Fintype (σ i)] in
theorem agree_retain (x y : ∀ i, σ i) :
    retain s x = retain s y ↔ agree s x y := by
  constructor
  · intro h i hi
    have he := congrFun (congrFun h x) i
    simpa [retain,hi] using he
  intro h
  funext z i
  by_cases hi : i ∈ s
  · simp [retain,hi,h i hi]
  simp [retain,hi]

theorem weight (x : ∀ i, σ i) :
    (cut R s).weight x = ∏ i ∈ s, (R i).w (x i) := by
  simp only [Cut.weight,cut,agree_retain,prob_agree]

end Independent

end Radial

end PMix.Fixed
