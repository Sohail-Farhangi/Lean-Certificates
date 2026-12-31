module

public import PMix.TapeGood
public import PMix.PhaseMarked

/-! # Histories with any countable collection of auxiliary spectral laws -/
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

abbrev Mark (n : ℕ) (ι : Type) := ι → ProbabilityMeasure (Book (n+2))
abbrev Panel (U : Atlas n) (ι : Type) := U.Screen × Mark n ι
abbrev Film (U : Atlas n) (ι : Type) := ℤ → Panel U ι

def screen (U : Atlas n) (ω : ℕ → Fin U.L.m) (M : ι → ProbabilityMeasure ℝ) (b k : ℕ) :
    Panel U ι :=
  (U.screen ω b k, fun i ↦ marked U ω (M i) b)

def film (U : Atlas n) (ω : ℕ → Fin U.L.m) (M : ι → ProbabilityMeasure ℝ) (b k : ℕ) :
    Film U ι :=
  fun l ↦ screen U ω M ((b:ℤ)+l).toNat k

def strip (z : Film U ι) : U.Tape := fun l ↦ (z l).1

omit [Countable ι] in
theorem strip_cont : Continuous (strip : Film U ι → U.Tape) :=
  continuous_pi fun l ↦ (continuous_apply l).fst

omit [Countable ι] in
theorem strip_shadow {z w : Film U ι} (h : w ∈ shadow z) : strip w ∈ shadow (strip z) := by
  have hu : MapClusterPt w atTop (past z) := h
  exact hu.continuousAt_comp strip_cont.continuousAt

def box (U : Atlas n) (ω : ℕ → Fin U.L.m) (ι : Type) (δ B : ℝ) : Set (Panel U ι) :=
  U.boundsFor ω δ B ×ˢ univ.pi (fun _ ↦ chamber (n+2))

omit [Countable ι] in
include A in
theorem box_compact : IsCompact (box U ω ι δ D.B) :=
  A.compact_bounds.prod (isCompact_univ_pi fun _ ↦ chamber_compact)

omit [Countable ι] in
include A in
theorem screen_in (b k : ℕ) : screen U ω M b k ∈ box U ω ι δ D.B :=
  ⟨A.screen_in b k,fun i _ ↦ subset_closure (mem_range.mpr ⟨(U.roofAt ω b,M i),rfl⟩)⟩

end Marked
end PMix.Reversal.Atlas
