module
public import Revision.AOrbits
public import Revision.ARule
public import Revision.ACost

/-! The diagonal continuous action on an array of translated observables. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
variable {Z P : Plane} {K : Type} [Group K] [MetricSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K] {ν : Measure K}
  [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
namespace Bundle
variable (p : Bundle Z P ν) (x : P.H)

open Spectral

theorem act_cont : Continuous (fun y : K × Lp ℝ 2 ν => (regular ν).A y.1 y.2) := by
  rw [continuous_iff_continuousAt]
  intro y
  apply tendsto_iff_dist_tendsto_zero.mpr
  have h₁ := (continuous_snd.tendsto y).dist (tendsto_const_nhds (x:=y.2))
  have h₂ := (((regular ν).cont y.2).comp continuous_fst).tendsto y |>.dist
    (tendsto_const_nhds (x:=(regular ν).A y.1 y.2))
  have ht := h₁.add h₂
  simp only [Function.comp_apply,dist_self,add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => dist_nonneg) (fun t => ?_)
  exact (dist_triangle _ ((regular ν).A t.1 y.2) _).trans
    (by rw [((regular ν).A t.1).isometry.dist_eq])

def diagonal (ν : Measure K) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] :
    Move K (Pair → Lp ℝ 2 ν) where
  act g w a := (regular ν).A g (w a)
  one _ := funext fun _ => (regular ν).one _
  mul g h _ := funext fun _ => (regular ν).mul g h _
  ct := continuous_pi fun a => act_cont.comp
    (continuous_fst.prodMk ((continuous_apply a).comp continuous_snd))

theorem all_rules : ∀ᵐ z ∂Z.μ, ∀ c a,
    p.field x z (a+c) = (regular ν).A (p.c c z)⁻¹ (p.field x (Z.S c z) a) :=
  ae_all_iff.mpr fun c => ae_all_iff.mpr fun a => p.rule x a c

end Bundle

end Katznelson.Lifting.Averaging
end
