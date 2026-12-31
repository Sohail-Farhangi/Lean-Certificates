module

public import PCoeff.LineageCouple
public import PCoeff.LineageBorder
public import PMix.DepthMargin
public import PMix.DepthLarge
public import PMix.DepthClash

/-! # Boundary layers and the location of a clash -/
@[expose] public section
noncomputable section

section
namespace PMix.Lineage.Atlas
open PMix.Fixed.Fabric
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.m} {δ : ℝ} {D : Settings U.mat}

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
end PMix.Lineage.Atlas
end

section
namespace PMix.Lineage.Atlas
open PMix.Fixed.Fabric
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.m} {δ : ℝ} {D : Settings U.mat}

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

variable {Q : Set (z.C A 0).Points} {c : ℝ}

theorem thin_boundary {δ c : ℝ} (n : ℕ) (hδ : 0 < δ) (hc : 0 < c) :
    ∃ L : ℝ, 0 < L ∧ expense n δ * L < c := by
  have h : 0 < expense n δ := by unfold expense; positivity
  refine ⟨c/2 / expense n δ,by positivity,?_⟩
  rw [mul_div_cancel₀ _ h.ne']
  exact half_lt_self hc

theorem good_large (hc : 3*c ≤ (z.C A 0).area.real Q) (hl : 0 < L)
    (hb : expense n δ * L < c) (i : ℕ)
    (h : ¬ c ≤ (z.C A 0).area.real (Q ∩ {p | min L (4*a) ≤ z.gap A t i p})) :
    c < (z.C A 0).area.real (Q ∩ z.good A t L a i) := by
  have : IsProbabilityMeasure (z.C A 0).area := A.probability _
  have hu : Q ⊆ z.rimAt A i L ∪ ((Q ∩ z.good A t L a i) ∪
      (Q ∩ {p | min L (4*a) ≤ z.gap A t i p})) := by
    intro p hp
    by_cases h₁ : p ∈ z.rimAt A i L
    · exact .inl h₁
    rcases lt_or_ge (z.gap A t i p) (min L (4*a)) with hm|hm
    · exact .inr (.inl ⟨hp,h₁,hm⟩)
    exact .inr (.inr ⟨hp,hm⟩)
  have ht := ((measureReal_mono (μ := (z.C A 0).area) hu).trans
    (measureReal_union_le _ _)).trans (add_le_add (z.small_rim A i hl) (measureReal_union_le _ _))
  linarith only [hc,ht,hb,lt_of_not_ge h]

end Depth
end PMix.Lineage.Atlas
end

section
namespace PMix.Lineage.Atlas
open PMix.Fixed.Fabric
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.m} {δ : ℝ} {D : Settings U.mat}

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
  rw [sweep,lower,Route.unwrap,(z.down A i).vertical,
    inv_mul_cancel_left₀ (z.down A i).pos.ne']

end Depth
end PMix.Lineage.Atlas
end
