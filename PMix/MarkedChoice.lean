module

public import PMix.MarkedWhole
public import PMix.MarkedPlay

/-! # The simultaneous marked choice over an abstract stationary parameter space -/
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

open Admitted PMix.Back
variable (A : U.Admitted ω D δ)

set_option synthInstance.maxSize 4096

open PMix.Twist
variable {ι : Type} [Countable ι] {M : ι → ProbabilityMeasure ℝ}

namespace Marked
variable {Y : Type} [MeasurableSpace Y] [TopologicalSpace Y] [OpensMeasurableSpace Y]


def Clear (z : Film U ι) : Prop :=
  ∃ u : U.states ω, u.val = (z 0).1.1 ∧ ∀ i : ι,
    (A.Frame u).Alone (A.intrinsic u ((z 0).1.2.map Prod.fst))
      ((z 0).2 i : Measure (Book (n+2)))

namespace Play
variable (P : Play U ω M Y)

theorem choose [StandardBorelSpace Y] [Nonempty Y] {m : Measure Y} [IsProbabilityMeasure m]
    (hd : ∀ i, Cascade.Diffuse (M i) (U.roofAt ω)) (h : MeasurePreserving P.step m m) :
    ∃ y : Y, Clear A (P.run y) := by
  let B := P.index.reel A
  have ht := P.index.family A h
  have hh i := B.whole ht (P.stream i (hd i))
  obtain ⟨y,hy⟩ := (ae_all_iff.mpr hh).exists
  exact ⟨y,P.index.node y,rfl,hy⟩

end Play
end Marked
end PMix.Reversal.Atlas
