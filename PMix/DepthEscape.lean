module

public import PMix.DepthLarge
public import PMix.DepthPay

/-! # Persistent escape from the union of all alignments -/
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

theorem clash_escape {Q : Set (z.C A 0).Points} {c : ℝ} (hc : 0 < c)
    (hm : ∀ᶠ i in atTop, c ≤ (z.C A 0).area.real (Q ∩ z.clashAt A t i)) :
    ∃ ε d : ℝ, 0 < ε ∧ 0 < d ∧
      ∀ᶠ i in atTop, d ≤ (z.C A 0).area.real (Q ∩ {p | ε ≤ z.gap A t i p}) := by
  have : IsProbabilityMeasure (z.C A 0).area := A.probability _
  obtain ⟨L,hl,hb⟩ := thin_boundary n A.reg.rich.pos (half_pos hc)
  refine ⟨L,c/2,hl,half_pos hc,?_⟩
  filter_upwards [hm] with i hi
  have he : Q ∩ z.clashAt A t i ⊆ z.rimAt A i L ∪ (Q ∩ {p | L ≤ z.gap A t i p}) := by
    rintro p ⟨hp,hq⟩
    exact (z.clash_far A hq L).imp_right fun h ↦ ⟨hp,h⟩
  have hv := (hi.trans (measureReal_mono he)).trans (measureReal_union_le _ _)
  linarith only [hv,hb,z.small_rim A i hl]

theorem persistent (t : ℝ) :
    PersistentEscape (z.C A 0).area (z.agree A t) (z.gap A t) := by
  intro Q hq hQ hp
  let c := (z.C A 0).area.real Q / 3
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨L,hl,hb⟩ := thin_boundary n A.reg.rich.pos hc
  obtain ⟨a,k,ha,hk,hd⟩ := z.available A hl
  have hε : 0 < min L (4*a) := lt_min hl (by positivity)
  by_cases h : ∀ᶠ i in atTop,
      c ≤ (z.C A 0).area.real (Q ∩ {p | min L (4*a) ≤ z.gap A t i p})
  · exact ⟨_,_,hε,hc,h⟩
  obtain ⟨i,hi,hs⟩ := ((not_eventually.mp h).and_eventually
    (z.sweep_spill A hq hl (mul_pos hk hc))).exists
  have hh := z.good_large A (t := t) (a := a) (Q := Q)
    (show 3*c ≤ (z.C A 0).area.real Q by unfold c; linarith) hl hb i hi
  exact z.clash_escape A (div_pos (mul_pos hk hc) hl)
    (z.clash_lower A hq hQ hh hl hk hs (hd i))

end Depth
end PMix.Reversal.Atlas
