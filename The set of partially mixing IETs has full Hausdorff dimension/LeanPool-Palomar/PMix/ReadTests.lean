module

public import PMix.ReadSample

/-! # Measurable horizontal discrepancy on a family of conditional laws -/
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
variable {g : X → U.states ω} {p : X → Graph}

variable {κ : Kernel X X} [IsMarkovKernel κ]

theorem sampled_tests (hg : Measurable g) (hp : Measurable p)
    (q : ℚ) (I : Finset ℕ) :
    Measurable fun x ↦ discrepancy (A.sampled g p κ x) (A.Frame (g x)).H.together
      (A.Frame (g x)).snapshot 1 q I := by
  let S := test Graph I
  have hS : MeasurableSet S := test_meas I
  let M := A.canopy (hg.comp (measurable_fst (β := X)))
  have hm : Measurable fun z : X × X ↦ p z.2 := hp.comp measurable_snd
  let E (x) := (A.Frame (g x)).snapshot ⁻¹' S
  have hE x : MeasurableSet (E x) := hS.preimage (A.Frame (g x)).snapshot_emb.measurable
  let F (x) := (A.Frame (g x)).H.together.move (1*q) ⁻¹' E x
  have hF x : MeasurableSet (F x) :=
    (hE x).preimage (((A.Frame (g x)).horizontal_meas _).prodMap
      ((A.Frame (g x)).horizontal_meas _))
  exact (A.sampled_event (g := g) (κ := κ) hp hF
    (hS.preimage (M.watch_across hm (1*q)))).sub
      (A.sampled_event (g := g) (κ := κ) hp hE (hS.preimage (M.watch hm)))

end Admitted
end PMix.Reversal.Atlas
