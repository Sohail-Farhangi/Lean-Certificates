module

public import PMix.DepthScale

/-! # The increasing union of same-floor events on the central source -/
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


namespace Depth
variable (z : Depth U ω)

def agreeAt (t : ℝ) (i : ℕ) :=
  z.lower A i ⁻¹' A.aligned (z.state i) ((z.scale i)⁻¹*t)

def agree (t : ℝ) := ⋃ i, z.agreeAt A t i

theorem agree_meas (t : ℝ) (i : ℕ) : MeasurableSet (z.agreeAt A t i) :=
  (A.maligned _ _).preimage (z.lower_mp A i).measurable

theorem magree (t : ℝ) : MeasurableSet (z.agree A t) := MeasurableSet.iUnion (z.agree_meas A t)

theorem agree_iff (t : ℝ) (i : ℕ) (p : (z.C A 0).Points) :
    p ∈ z.agreeAt A t i ↔
    (z.C A i).label (z.lower A i ((z.C A 0).V.move t p)) = (z.C A i).label (z.lower A i p) ∧
    (z.C A i).ht (z.lower A i ((z.C A 0).V.move t p)) = (z.C A i).ht (z.lower A i p) := by
  rw [lower,(z.down A i).vertical (z.C A i) (z.C A 0)]
  rfl

theorem agree_mono (t : ℝ) : Monotone (z.agreeAt A t) := by
  apply monotone_nat_of_le_succ
  intro i p hp
  rw [z.agree_iff A] at hp ⊢
  rw [z.lower_succ A,z.lower_succ A]
  have h := (z.returns A i).synchronized (z.C A (i+1)) (z.C A i) hp.1 hp.2
  exact ⟨h.1,h.2.1⟩

end Depth
end PMix.Reversal.Atlas
