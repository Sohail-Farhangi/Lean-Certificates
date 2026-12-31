module

public import PCoeff.Realizations
public import PCoeff.Section

/-! # Scheduled lower bound with explicit linear losses -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

open Real Pressure
open scoped Classical
variable {ι α : Type} {G : Gauge α} {p : ℝ}

namespace Charts
open Site
variable (A : Charts G d) {D : ι → Site α} {l m : List ι} {n : ℕ}

variable {A} {M : ℕ} {W B ε K : ℝ}

variable {S : ℕ → Site α} (R : Schedule A S p ε W B)

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {X : Ω → Space d}
  {z : Ω → Choices S} {s : Set (Space d)}


variable [IsProbabilityMeasure ν]

include R in
theorem schedule_dimension (hd : 1 ≤ d) (hM : Depth A M)
    (ht : Tilt G M p) (q : Tracks A S ε ν X z) (hs : ∀ u, X u ∈ s) :
    ENNReal.ofReal (Section.rhs (k:=d) p - 10*M*ε) ≤ dimH s := by
  obtain ⟨K,hK⟩ := allowance_exists A p W B
  have h := realizations R hM hK ht q
  have hδ : 0 ≤ ε*(2*M) := mul_nonneg R.nonneg (by positivity)
  have hh := sample_dimension q.meas (full_mass q.meas hs (ν:=ν)) hd
    (enlarge_pos (zero_lt_one.trans_le A.ge) _ _) A.f_slice.un hK.big hδ h
  have he : Section.rhs (k:=d) p - 10*M*ε = floorDim d p (ε*(2*M)) := by
    unfold Section.rhs ambient floorDim
    ring
  rwa [he]

end Charts

end Radial

end PMix.Fixed
