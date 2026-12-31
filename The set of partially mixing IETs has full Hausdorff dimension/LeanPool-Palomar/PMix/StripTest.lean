module

public import PMix.StripSpectral

/-! # Recovering both old marginals and testing a mixed picture law -/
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


theorem old_marginals (v : A.SpectralView A.chain.channels u L b k π) :
    FixedMarginals (L.map Prod.snd) := by
  let T := exchange (evenOrder n) (U.family.parameter ω)
  have hh : GraphLimit T (L.map Prod.snd) := by
    have he := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ v.law continuous_snd
    simp only [A.record_old] at he
    exact ⟨k,v.late,he⟩
  exact hh.marginals (exchange_preserves _ (U.family.normalized ω))

theorem old_tests {g : Plane → ℝ} (v : A.SpectralView A.chain.channels u L b k π)
    (h : Masks (L.map Prod.fst) b F f)
    (hm : Measurable g) (hg : ∀ p, |g p| ≤ 1)
    (hc : ∀ᵐ y ∂(L.map Prod.snd : Measure Plane), ContinuousAt g y) :
    Tendsto (fun j ↦ ∫ z, F (b j) z.1 * g z.2 ∂(recordLaw U ω (b j) (k j) : Measure Picture))
      atTop (𝓝 (∫ z, f z.1 * g z.2 ∂(L : Measure Picture))) := by
  have hh (f : Graph → ℝ) (h : Mask f) (z : Picture) : |f z.1 * g z.2| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hg _)).trans (h.bound _)
  refine Weak.integral (f := fun j (z : Picture) ↦ F (b j) z.1 * g z.2)
    (g := fun z ↦ f z.1 * g z.2) v.law
    (fun j ↦ ((h.now _).meas.comp measurable_fst).mul (hm.comp measurable_snd))
    ((h.thenMask.meas.comp measurable_fst).mul (hm.comp measurable_snd))
    (fun _ ↦ .of_forall (hh _ (h.now _))) (.of_forall (hh _ h.thenMask)) ?_
  have hf : MeasurePreserving Prod.fst (L : Measure Picture) (L.map Prod.fst : Measure Graph) :=
    ⟨measurable_fst,rfl⟩
  have hs : MeasurePreserving Prod.snd (L : Measure Picture) (L.map Prod.snd : Measure Plane) :=
    ⟨measurable_snd,rfl⟩
  filter_upwards [hf.quasiMeasurePreserving.ae h.approach,hs.quasiMeasurePreserving.ae hc]
    with z hz hs'
  apply Weak.by_seq
  intro a ha w hw
  exact (hz.comp (ha.prodMk hw.fst_nhds)).mul (hs'.tendsto.comp hw.snd_nhds)

end Admitted
end PMix.Reversal.Atlas
