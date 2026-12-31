module

public import PMix.SeenOld
public import PMix.SeenCompact
public import PMix.SeenTransport
public import PMix.WeakKernel
public import PMix.BackBorel

/-! # All scales of the comparison in a common compact envelope -/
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

abbrev Screen (U : Atlas n) := U.Cell × ProbabilityMeasure Picture
abbrev Tape (U : Atlas n) := ℤ → U.Screen

def screen (U : Atlas n) (ω : ℕ → Fin U.L.m) (m k : ℕ) : U.Screen :=
  (U.cell ω m,recordLaw U ω m k)

def tape (U : Atlas n) (ω : ℕ → Fin U.L.m) (m k : ℕ) : U.Tape :=
  fun i ↦ U.screen ω ((m:ℤ)+i).toNat k

def boundsFor (U : Atlas n) (ω : ℕ → Fin U.L.m) (δ c : ℝ) :=
  U.box δ c ×ˢ framesAt U ω

include A in
theorem Admitted.compact_bounds :
    IsCompact (U.boundsFor ω δ D.B) :=
  (U.box_compact _ _).prod A.frames_compact

include A in
theorem Admitted.screen_in (m k : ℕ) : U.screen ω m k ∈ U.boundsFor ω δ D.B :=
  ⟨U.in_box ω A.reg m,subset_closure (mem_range.mpr ⟨(m,k),rfl⟩)⟩

include A in
theorem Admitted.tape_extract (b k : ℕ → ℕ) :
    ∃ z : U.Tape, ∃ a : ℕ → ℕ, StrictMono a ∧
      Tendsto (fun j ↦ U.tape ω (b (a j)) (k (a j))) atTop (𝓝 z) := by
  have hc := isCompact_univ_pi fun _ : ℤ ↦ A.compact_bounds
  obtain ⟨z,_,a,ha,ht⟩ := hc.tendsto_subseq (x := fun j ↦ U.tape ω (b j) (k j))
    (fun j i _ ↦ A.screen_in _ _)
  exact ⟨z,a,ha,ht⟩

end PMix.Reversal.Atlas
