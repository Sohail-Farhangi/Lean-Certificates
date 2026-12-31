module

public import PCoeff.NearbyRecovery

/-! # An absolute drift floor and a logarithmic lower bound for each symbol -/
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

theorem bounds [NeZero k] (h : Wide A δ)
    {J : Square k} (hs : Jᵀ = -J) (hu : IsUnit J) (hj : ∀ i, Preserves J (A i))
    {μ : ProbabilityMeasure (Flag k δ)} (hm : (h.walk P).push μ = μ)
    {ε : ℝ} (he : 0 < ε)
    (hg : ∀ M : Square k, 3/4 < (μ : Measure (Flag k δ)).real {z | growsOn M ε z})
    (i : ι) :
    let F := Real.log (capFactor J δ)
    let t := ∫ z, increment (A i) z ∂(μ : Measure (Flag k δ))
    (Real.log ε - F)/2 ≤ t ∧ Real.log (second (A i)) ≤ 2*t + (F - 3*Real.log ε)/2 := by
  have hor := link_zero hm h.adm (fun _ ↦ rfl) h.sep hs hu
    (Absolute.transverse_all (by have := h.dim; omega) J) h.pos h.le hj h.grows
  exact average_bounds hs hu h.pos ((h.adm i).controlled (hj i) h.le)
    (p := first) (v := transverseRow) (fun z ↦ z.2.1) hor
    (increment_integrable (h.adm i) μ) (fun z ↦ z.2.1.flux_pos (h.adm i)) he
    ⟨_,growsOn_meas _ _ _,(hg _).le,fun _ hz ↦ growsOn.flux_ge he hz (h.adm i)⟩

end PMix.Fixed.Boost
