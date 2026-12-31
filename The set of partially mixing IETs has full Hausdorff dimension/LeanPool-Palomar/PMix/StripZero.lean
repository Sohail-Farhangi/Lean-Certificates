module

public import PMix.StripSpectral

/-! # The limit of every fixed positive-width strip correlation vanishes -/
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
variable {u : U.states ω} {b : ℕ → ℕ} {p : Plane} {t : ℝ}



open PMix.Twist PMix.Sectors Period
open scoped Classical ComplexConjugate


open PMix.Twist.Hull
variable {J : ProbabilityMeasure Graph} {k : ℕ → ℕ} {f : Graph → ℝ} {F : ℕ → Graph → ℝ}

open PMix.Tower
variable {M : ProbabilityMeasure ℝ} {ρ : ProbabilityMeasure (Book (n+2))}

open PMix.Motion Stage
variable {j : ℕ} {i I K : Fin (n+2)} {r l : ℕ}

variable {L : ProbabilityMeasure Picture}
    {π : A.chain.Channel → ProbabilityMeasure (Book (n+2))}

set_option synthInstance.maxSize 4096

open PMix.Reversal.Strip
variable {M : Fin (n+2)} {s a s' a' : ℕ} {α β : ℝ} {E B B' : Set ℝ}


theorem strip_zero (v : A.SpectralView A.chain.channels u L b k π)
    (h : Masks (L.map Prod.fst) b F f)
    (ha : 0 ≤ α) (hb : α < β)
    (hu : ∀ᶠ j in atTop, A.UniformStrip (b j) (k j) I K
      (levels (U.scaleAt ω (b j)) α β) (F (b j)))
    (he : (A.chain.level s').Names (flag E)) (hr : a+1 < A.chain.clock s M)
    {z : ℝ} (hz : Tendsto (fun j ↦ ∫ p, readWeight U ω (b j) (k j) (F (b j)) p *
      checkOld U ω (k j) E ((U.stage ω s).floorSet M a) ((U.stage ω s).floorSet M (a+1)) p
        ∂μ.prod μ) atTop (𝓝 z)) : z = 0 := by
  obtain ⟨c,hc,hbnd⟩ := A.strip_area ha hb
  have h₀ := A.vanish_energy v h hr
  have hl : (c*z)^2 ≤ 0 := by
    refine le_of_tendsto_of_tendsto ((hz.const_mul c).pow 2) h₀ ?_
    filter_upwards [hu,v.high.eventually hbnd,v.high.eventually (eventually_ge_atTop s),
      v.high.eventually (eventually_ge_atTop s')] with j hj hcj hs hs'
    refine le_trans ?_ (hj.spectral (A.chain.later_names hs' he) hs hr)
    rw [mul_pow,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc.le hcj _) (sq_nonneg _)
  exact (mul_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hl (sq_nonneg _)))).resolve_left hc.ne'

end Admitted
end PMix.Reversal.Atlas
