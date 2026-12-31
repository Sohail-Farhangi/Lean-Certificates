module

public import PMix.DepthMargin

/-! # Finding a large set of close pairs clear of chart boundaries -/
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
end PMix.Reversal.Atlas
