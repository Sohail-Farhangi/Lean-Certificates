module

public import PCoeff.PlantSurvive
public import PCoeff.PlantSum

/-! # Cylinders after forgetting all the dummy symbols -/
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


variable [MeasurableSpace ι] {ν : Measure (ℕ → ι)} [IsProbabilityMeasure ν]

theorem price_name (h : Paid F.P ε ν) (n : ℕ)
    (x : Choices (initial (sites F S) n)) :
    ν.real (name (choices F S) n x) ≤ exp (ε*n) * (sample (initial (sites F S) n)).w x := by
  let B (v : Fin n → ι) : Set (ℕ → ι) :=
    if assignFin F S v = x then {ω | flat ω n = v} else ∅
  have hs : name (choices F S) n x ⊆ ⋃ v, B v := by
    intro ω hω
    have he : assignFin F S (flat ω n) = x := hω
    exact Set.mem_iUnion.mpr ⟨flat ω n,by simp [B,he]⟩
  refine (measureReal_mono hs).trans ((measureReal_iUnion_fintype_le B).trans ?_)
  rw [← fibres,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v _
  by_cases hx : assignFin F S v = x
  · simpa only [B,hx,ite_true] using h n v
  simp [B,hx]

end Plant


end Radial

end PMix.Fixed
