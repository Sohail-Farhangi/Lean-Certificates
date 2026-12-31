module

public import PMix.DepthSweep
public import PMix.BorderUse
public import PMix.DepthAttain

/-! # Removing the boundary and the already separated points -/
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

def rimAt (i : ℕ) (L : ℝ) := z.lower A i ⁻¹' A.boundary (z.state i) L

theorem mrimAt (i : ℕ) (L : ℝ) : MeasurableSet (z.rimAt A i L) :=
  (A.mboundary _ _).preimage (z.lower_mp A i).measurable

theorem small_rim (i : ℕ) (hl : 0 < L) :
    (z.C A 0).area.real (z.rimAt A i L) ≤ expense n δ * L := by
  rw [rimAt,(z.lower_mp A i).measureReal_preimage (A.mboundary _ _).nullMeasurableSet]
  exact A.boundary_bound _ hl

def good (t L a : ℝ) (i : ℕ) :=
  (z.rimAt A i L)ᶜ ∩ {p | z.gap A t i p < min L (4*a)}

theorem mgood (t L a : ℝ) (i : ℕ) : MeasurableSet (z.good A t L a i) :=
  (z.mrimAt A i L).compl.inter (measurableSet_lt (z.mgap A t i) measurable_const)

def vgap (t : ℝ) (i : ℕ) (p : (z.C A 0).Points) :=
  |(z.C A i).ht (z.lower A i p) - (z.C A i).ht (z.lower A i ((z.C A 0).V.move t p))|

theorem mvgap (t : ℝ) (i : ℕ) : Measurable (z.vgap A t i) :=
  continuous_abs.measurable.comp
    ((((z.C A i).mht.comp (z.lower_mp A i).measurable)).sub
      (((z.C A i).mht.comp (z.lower_mp A i).measurable).comp
        ((z.C A 0).vertical_meas t)))

theorem vgap_le (t : ℝ) (i : ℕ) (p : (z.C A 0).Points) :
    z.vgap A t i p ≤ z.gap A t i p := by
  change |(z.locate A i p).2-(z.locate A i ((z.C A 0).V.move t p)).2| ≤ _
  rw [← Real.dist_eq]
  exact le_max_right _ _

end Depth
end PMix.Reversal.Atlas
