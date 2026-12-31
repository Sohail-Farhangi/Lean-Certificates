module

public import PMix.ProbeFirm
public import PMix.OrbitSeparate

/-! # The product-law comparison on nondiagonal components -/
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

variable {X : Type*} [MeasurableSpace X] (A : U.Admitted ω D δ)

namespace Admitted
variable {u : U.states ω} {b : ℕ → ℕ} {p : Plane} {t : ℝ}



theorem Firm.separated {ν : Measure (A.Frame u).Pair} (h : A.Firm u ν)
    (hn : ¬ (∀ᵐ q ∂ν, q.1 = q.2)) : Twist.Separated (A.Frame u).area ν := by
  let C := A.Frame u
  have : IsProbabilityMeasure C.area := A.probability _
  have he : ErgodicLaw (fun t ↦ ⇑(C.V.move t)) C.area := by
    change ErgodicLaw _ (A.Frame u).area
    rw [← h.1.first]
    exact push_ergodic (V:=fun t ↦ ⇑(C.V.together.move t)) measurable_fst h.1.erg
      (fun t ↦ ⟨t,.of_forall fun _ ↦ rfl⟩)
  exact Twist.separate (T:=C.V) C.v_area he (h.2.resolve_left hn)

end Admitted
end PMix.Reversal.Atlas
