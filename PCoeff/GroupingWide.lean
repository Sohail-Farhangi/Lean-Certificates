module

public import PCoeff.AbsoluteTransverse
public import PCoeff.LineageFit
public import PMix.FlagMoment
public import PMix.ReturnSpread
public import PMix.DualForm
public import PMix.StationaryDrift

/-! # Uniform algebraic hypotheses for every sufficiently inclusive dictionary -/
@[expose] public section
noncomputable section
open Matrix MeasureTheory PMix.Window
open scoped Matrix
namespace PMix.Wedge

variable {k : ℕ} {ι : Type*} {δ : ℝ} {D : ι → Square k}

structure Wide (D : ι → Square k) (δ : ℝ) : Prop where
  dim : 4 ≤ k
  pos : 0 < δ
  le : δ * k ≤ 1
  adm : ∀ i, Admissible δ (D i)
  sep : Separating D
  symp : ∃ J : Square k, Jᵀ = -J ∧ IsUnit J ∧ ∀ i, Preserves J (D i)
  grows : ∀ i j, 2 ≤ total ((D i).row j)
  high : ∀ C : ℝ, ∃ w, C < second (multiply D w)

theorem Wide.positive [Fintype ι] (h : Wide D δ) {L : WalkLaw ι (Flag k δ)}
    (ha : ∀ i, L.move i = advance (h.adm i))
    {μ : Measure (Flag k δ)} [IsProbabilityMeasure μ] (hL : L.push μ = μ) :
    0 < mean L μ D := by
  have : NeZero k := ⟨by have := h.dim; omega⟩
  obtain ⟨J,hs,hu,hp⟩ := h.symp
  exact mean_positive hL h.adm ha h.sep hs hu
    (PMix.Fixed.Absolute.transverse_all (by have := h.dim; omega) J) h.pos h.le hp h.grows h.high

theorem Wide.growth (h : Wide D δ) : PMix.Lineage.Growth D δ :=
  ⟨h.pos,h.dim,h.adm,h.grows⟩

end PMix.Wedge
