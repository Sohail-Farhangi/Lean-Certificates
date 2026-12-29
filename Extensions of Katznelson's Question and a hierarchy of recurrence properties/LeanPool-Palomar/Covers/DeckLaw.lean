module
public import Covers.Dichotomy
public import Covers.MeanGap
public import Mathlib.MeasureTheory.Integral.Prod

/-! Any two invariant laws have the same base marginal, by translation invariance and Fubini. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven.Tempo
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Gears Routing Loom Stages Spin Charts

variable {S : Set Profile} {D : Device S} (B : Tempo D)
open scoped ENNReal

open Belief Belief.Law
variable {B} {μ : ProbabilityMeasure D.X}

theorem fixed_below (h : B.flow.InvariantLaw μ) (f : Deck → ℝ) (d : Deck) (n : ℕ) :
    (∫ x, f (cut n d + D.base x) ∂(μ:Measure D.X)) =
      ∫ x, f (D.base x) ∂(μ:Measure D.X) :=
  (B.E.stable h (D.L.ray_mem n d)).integral_comp
    (D.L.ray n d).home.measurableEmbedding (fun x => f (D.base x))

theorem fixed_all (h : B.flow.InvariantLaw μ) {f : Deck → ℝ} (hf : Continuous f) (d : Deck) :
    (∫ x, f (d + D.base x) ∂(μ:Measure D.X)) =
      ∫ x, f (D.base x) ∂(μ:Measure D.X) := by
  let g : C(Deck × D.X,ℝ) := ⟨_,hf.comp (continuous_fst.add (D.base_cont.comp continuous_snd))⟩
  have ht : Tendsto (fun n => cut n d) atTop (𝓝 d) := by
    apply tendsto_pi_nhds.mpr
    intro i
    exact tendsto_const_nhds.congr' (f₁:=fun _ => d i)
      ((eventually_gt_atTop i).mono fun _ hi => (ite_eq_left hi).symm)
  have hc := ((int_cont μ).comp g.curry.continuous).continuousAt.tendsto.comp ht
  exact tendsto_nhds_unique hc
    (tendsto_const_nhds.congr (fun n => (fixed_below h f d n).symm))

theorem same_deck {ν : ProbabilityMeasure D.X} (h : B.flow.InvariantLaw μ)
    (h' : B.flow.InvariantLaw ν) {f : Deck → ℝ} (hf : Continuous f) :
    (∫ x, f (D.base x) ∂(μ:Measure D.X)) = ∫ x, f (D.base x) ∂(ν:Measure D.X) := by
  have hi : Integrable (fun z : D.X × D.X => f (D.base z.1 + D.base z.2))
      ((μ:Measure D.X).prod ν) :=
    intg (hf.comp ((D.base_cont.comp continuous_fst).add (D.base_cont.comp continuous_snd)))
  have he := integral_integral_swap (f:=fun x y => f (D.base x + D.base y)) hi
  simp_rw [fixed_all h' hf,add_comm (D.base _) (D.base _),fixed_all h hf] at he
  simpa using he.symm

end Katznelson.Eleven.Tempo
end
