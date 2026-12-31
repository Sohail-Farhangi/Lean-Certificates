module

public import PMix.MarkedLift

/-! # Mark laws on a realized film are advanced by the integer matrices -/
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
variable {z w : Film U ι} {b k : ℕ → ℕ}


theorem next (hz : z ∈ actual U ω M) (i : ι) :
    ((z 0).2 i).map (U.advance (z 0).1.1.2.2) = (z 1).2 i := by
  obtain ⟨b,k,_,_,ht,hs⟩ := realize_adjacent hz
  exact advance_limit (U:=U) (ω:=ω) (M:=M i) (b:=b) (tendsto_pi_nhds.mp ht.snd_nhds i)
    (tendsto_pi_nhds.mp hs.snd_nhds i) ht.fst_nhds.fst_nhds.snd_nhds.snd_nhds

theorem tuned (hz : z ∈ actual U ω M) (i : ι) :
    ∀ᵐ x ∂((z 0).2 i : Measure (Book (n+2))), Tuned x := by
  obtain ⟨b,k,_,_,ht,_⟩ := realize_adjacent hz
  exact tuned_limit (U:=U) (ω:=ω) (M:=M i) (b:=b) (tendsto_pi_nhds.mp ht.snd_nhds i)

theorem exit (hz : z ∈ actual U ω M) (i : ι)
    (hd : Cascade.Diffuse (M i) (U.roofAt ω)) :
    ExitNull ((z 0).2 i : Measure (Book (n+2))) := by
  obtain ⟨b,k,hb,_,ht,_⟩ := realize_adjacent hz
  exact exit_null hd hb (tendsto_pi_nhds.mp ht.snd_nhds i)

end Marked
end PMix.Reversal.Atlas
