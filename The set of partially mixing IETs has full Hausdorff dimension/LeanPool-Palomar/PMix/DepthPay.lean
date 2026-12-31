module

public import PMix.DepthBill
public import PMix.TubeRise

/-! # Disagreements of positive area at all sufficiently deep tests -/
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

theorem clash_lower (hq : MeasurableSet Q) (hQ : Q ⊆ (z.agree A t)ᶜ)
    (hh : c < (z.C A 0).area.real (Q ∩ z.good A t L a i))
    (hl : 0 < L) (hk : 0 < k)
    (hs : ((z.C A 0).area.prod volume).real (spill (z.sweep A i) Q L) < k*c)
    (hd : ∀ γ : ℝ, 0 < γ → ∀ᶠ b in atTop, ∃ E : Set (z.C A i).Points, (z.C A i).Layer E ∧
        (z.C A i).Displaced E L a k γ ∧ z.lower A i ⁻¹' E = z.test A b) :
    ∀ᶠ b in atTop, k*c / L ≤ (z.C A 0).area.real (Q ∩ z.clashAt A t b) := by
  have : IsProbabilityMeasure (z.C A 0).area := A.probability _
  obtain ⟨γ,hγ,B,hB,hb,hc,h⟩ := rise_subset (hq.inter (z.mgood A t L a i))
    (z.mvgap A t i) (fun _ hp ↦ z.vgap_pos A hp.2 (hQ hp.1)) hh
  filter_upwards [hd γ hγ] with b hE
  obtain ⟨E,he,hD,hT⟩ := hE
  have hm := bill_bound_subset (z.msweep A i) (z.sweep_mp A i) hq hb (z.mclashAt A t b)
    (hB.trans inter_subset_left) hl (show 0 < 2*k by positivity)
    (fun p hp ↦ z.clash_bill A hl (hB hp).2 (h p hp) he hD hT)
  rw [div_le_iff₀ hl]
  linarith only [hm,hs,mul_lt_mul_of_pos_left hc hk]

end Depth
end PMix.Reversal.Atlas
