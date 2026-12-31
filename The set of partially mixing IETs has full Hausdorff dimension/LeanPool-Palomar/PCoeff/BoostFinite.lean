module

public import PCoeff.BoostDriver

/-! # Quantitative transverse drift on all sufficiently long blocks -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
open Matrix PMix.Window PMix.Tree PMix.Wedge Finset
open scoped Matrix
namespace PMix.Fixed.Boost

variable {k : ℕ} {δ ρ : ℝ} {ι η : Type*} [Fintype ι] [Fintype η]
  {A : ι → Square k} {D : η → Square k} (P : Dictionary ι) (Q : Dictionary η)
  (hp : 0 < ρ) (hl : ρ < 1)

theorem Fast.finite {T : ℝ} (h : Wide A δ) (ht : 0 < T) (hf : Fast A δ T P) :
    ∀ᶠ n : ℕ in atTop, ∀ j (x : Flag k δ),
      n*T/2 ≤ P.iid.ev j n (fun w ↦ increment (multiply A w) x) := by
  let L := h.walk P
  have hs (μ : ProbabilityMeasure (Flag k δ))
      (he : ∀ f, (∫ z, L.op f z ∂μ) = ∫ z, f z ∂μ) :
      T ≤ ∫ z, h.reward P z ∂μ := by
    rw [Wide.reward,WalkLaw.integrate]
    exact hf h μ (L.stationary he)
  filter_upwards [uniform_drift L.op L.after L.step (h.reward P) ht hs] with n hn j x
  rw [h.drift_sum P]
  simpa only [L.iterate_integral] using hn x

end PMix.Fixed.Boost
