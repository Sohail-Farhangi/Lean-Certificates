module

public import PMix.DepthMargin
public import PMix.DepthAvailable

/-! # A contradiction test using the marked bottom block -/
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

open PMix.Isolation
variable {t L ε k R a : ℝ} {i j : ℕ}

def clashAt (t : ℝ) (i : ℕ) : Set (z.C A 0).Points :=
  {p | ¬ (p ∈ z.test A i ↔ (z.C A 0).V.move t p ∈ z.test A i)}

theorem mtest (i : ℕ) : MeasurableSet (z.test A i) := by
  obtain ⟨_,_,_,_,h⟩ := A.uniform_motion
  exact (h (z.state i) 0).1.preimage (z.lower_mp A i).measurable

theorem mclashAt (t : ℝ) (i : ℕ) : MeasurableSet (z.clashAt A t i) :=
  dispute_meas ((z.C A 0).vertical_meas t) (z.mtest A i)

variable {p : (z.C A 0).Points}

theorem clash_far (h : p ∈ z.clashAt A t i) (L : ℝ) :
    p ∈ z.rimAt A i L ∨ L ≤ z.gap A t i p := by
  by_contra! hn
  exact h ((A.clear_of_close (z.state i) (x := z.lower A i p)
    (y := z.lower A i ((z.C A 0).V.move t p)) hn.1 hn.2).2.2.2 0)

theorem vgap_pos (hg : p ∈ z.good A t L a i) (hp : p ∉ z.agree A t) :
    0 < z.vgap A t i p := by
  have hl := (A.clear_of_close (z.state i) (x := z.lower A i p)
    (y := z.lower A i ((z.C A 0).V.move t p)) hg.1 (lt_min_iff.mp hg.2).1).1
  apply abs_pos.mpr
  intro he
  exact hp (mem_iUnion.mpr ⟨i,(z.agree_iff A t i p).mpr ⟨hl.symm,(sub_eq_zero.mp he).symm⟩⟩)

theorem shift_at (p : (z.C A 0).Points) (i : ℕ) (s : ℝ) :
    z.lower A i (z.sweep A i s p) = (z.C A i).V.move s (z.lower A i p) := by
  rw [sweep,lower,(z.down A i).vertical (z.C A i) (z.C A 0),
    inv_mul_cancel_left₀ (z.down A i).pos.ne']

end Depth
end PMix.Reversal.Atlas
