module

public import PMix.ProbePull
public import PMix.AccessRecording

/-! # Passing uniform separation back through a full path -/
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

namespace Path
variable (P : U.Path ω) (A : U.Admitted ω D δ)
open PMix.Isolation


variable {ν : P.Law A} {b e : ℝ}

def IsolatedAt (j : ℕ) (ν : Measure (P.rows A j).Pair) (b e : ℝ) :=
  ∀ F : Set (P.rows A j).Points, MeasurableSet F → (P.rows A j).Layer F →
    ∀ t : ℝ, 0 ≤ t → e < (P.rows A j).area.real ((P.rows A j).fault F t) →
    b < ν.real ((P.rows A j).clash F)

theorem pulled_gap (h : P.Transport A ν) (ha : ∀ j, P.IsolatedAt A j (ν j) b e)
    (j : ℕ) {F : Set (P.rows A 0).Points} (hm : MeasurableSet F)
    (hf : (P.rows A j).Layer (Return.unwrap (P.rows A 0) (P.rows A j) (P.scale j) ⁻¹' F))
    {t : ℝ} (ht : 0 ≤ t) (hw : e < (P.rows A 0).area.real ((P.rows A 0).fault F t)) :
    b < (ν 0).real ((P.rows A 0).clash F) := by
  rw [← (P.initial A h j).measureReal_preimage ((P.rows A 0).clash_meas hm).nullMeasurableSet]
  have hp := (P.from_start A j).pos
  apply ha j _ (hm.preimage (Return.borel _ _ _)) hf (P.scale j*t) (mul_nonneg hp.le ht)
  rw [(P.from_start A j).fault_mass _ _ _ hm,inv_mul_cancel_left₀ hp.ne']
  exact hw

end Path
end PMix.Reversal.Atlas
