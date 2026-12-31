module

public import PCoeff.BoostMix

/-! # Stationarity of the mixture as a perturbation of the short walk -/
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

open BoundedContinuousFunction

theorem near (h : Wide A δ) (H : Wide (Sum.elim A D) δ)
    {μ : ProbabilityMeasure (Flag k δ)}
    (hm : (H.walk (mix P Q hp hl)).push μ = μ) :
    ∃ ν, Nearby.Blend (h.walk P) ρ μ ν := by
  let L := H.walk (mix P Q hp hl)
  let R : WalkLaw η (Flag k δ) :=
    ⟨Q.free,Q.pos,Q.total,fun i ↦ L.move (.inr i),fun i ↦ L.cont (.inr i)⟩
  refine ⟨⟨R.push μ,inferInstance⟩,?_⟩
  intro f
  have he := (L.fixed_iff μ).mp hm f f.continuous
  change ∑ i, (mix P Q hp hl).free i * (∫ z, f (L.move i z) ∂μ) = _ at he
  rw [split] at he
  change _ = _ + ρ * (∫ z, f z ∂(R.push μ))
  rw [WalkLaw.op,WalkLaw.integrate,R.push_integral μ f.continuous]
  exact he.symm

end PMix.Fixed.Boost
