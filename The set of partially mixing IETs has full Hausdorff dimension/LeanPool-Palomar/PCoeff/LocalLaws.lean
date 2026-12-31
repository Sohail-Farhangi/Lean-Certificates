module

public import PCoeff.LocalLaw

/-! # Obtaining both one-sided probabilities from a common test -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed.LocalTest

open PMix.Tree PMix.Window Real Finset
open scoped Classical
variable {ι : Type*} [Fintype ι] {P : Dictionary ι}
  {E F : ℕ → List ι → Prop}

def readWord (back : Bool) (w : List ι) := if back then w.reverse else w

def Clear (E : ℕ → List ι → Prop) (back : Bool) (N : ℕ) (ω : ℕ → ι) : Prop :=
  ∀ n ≥ N, ∀ b, E n (readWord back (segment ω b n))

variable [MeasurableSpace ι] [MeasurableSingletonClass ι]

theorem laws (he : Scarce P (fun n w ↦ ¬ E n w)) :
    ∃ N : ℕ, ∀ back : Bool, ∃ μ : Measure (ℕ → ι), IsProbabilityMeasure μ ∧
      Budget P μ ∧ ∀ᵐ ω ∂μ, Clear E back N ω := by
  obtain ⟨μ,hm,hb,M,hM⟩ := law he
  obtain ⟨ν,hn,hc,N,hN⟩ := law (flip he)
  refine ⟨max M N,?_⟩
  rintro (_|_)
  · refine ⟨μ,hm,hb,?_⟩
    filter_upwards [hM] with ω hω n hn b
    exact not_not.mp (hω n (by omega) b)
  · refine ⟨ν,hn,hc,?_⟩
    filter_upwards [hN] with ω hω n hn b
    exact not_not.mp (hω n (by omega) b)

end PMix.Fixed.LocalTest
