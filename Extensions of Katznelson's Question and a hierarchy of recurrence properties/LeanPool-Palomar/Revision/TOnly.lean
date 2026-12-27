module
public import Revision.TIntegrate
public import Revision.TMinimal

/-! Uniqueness of the invariant law and strict ergodicity from the balanced grids. -/
@[expose] public section
noncomputable section
namespace Katznelson.Stack
open Finset
open Set TopologicalSpace Filter Topology Function
open Hull Hull.Motion
open CentralShift DualGraph Drive
open scoped Matrix.Norms.L2Operator Tower.Chain


open MeasureTheory
variable {n : ℕ} {c : State n} {μ : ProbabilityMeasure (X n)}

theorem near (hμ : (Run c.1).InvariantLaw μ) (F : C(X n,ℝ)) (j m : ℕ) (hm : 0 < m)
    (w : ZMod (drum.T j) → ℝ) {ε : ℝ}
    (h : ∀ x, |grid c.1 F j m x - w (drum.coord j x.1)| < ε) :
    |(∫ x, F x ∂(μ : Measure (X n))) -
      (∫ x, w (drum.coord j x.1) ∂(μ : Measure (X n)))| ≤ ε := by
  let A := grid c.1 F j m
  let B := fun x : X n => w (drum.coord j x.1)
  have ha : Continuous A := by
    unfold A grid CompactGrid.mean
    apply continuous_finsetSum
    intro l _
    apply Continuous.mul continuous_const
    exact F.continuous.comp ((c.1 ^ (l.val * drum.T j)).home).continuous
  have hb : Continuous B := (continuous_of_discreteTopology (f:=w)).comp ((drum.coord_cont j).comp continuous_fst)
  have hi : Integrable A (μ : Measure (X n)) :=
    ha.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hk : Integrable B (μ : Measure (X n)) :=
    hb.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← int_grid hμ F j m hm,← integral_sub hi hk]
  exact abs_integral_le_integral_abs.trans (by simpa using integral_mono (hi.sub hk).abs (integrable_const ε) (fun x => (h x).le))

theorem strict (hg : Tri c.1 (drum.point 1)) (h : ∀ F : C(X n,ℝ), ∀ ε, 0 < ε → Balanced c F ε) :
    Revised.Strict c.1.home := by
  have hu : ∃! μ, (Run c.1).InvariantLaw μ := by
    obtain ⟨μ,hμ⟩ := (Run c.1).invariant_exists
    refine ⟨μ,hμ,fun ν hν => ?_⟩
    apply ProbabilityMeasure.toMeasure_injective
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    let F : C(X n,ℝ) := ⟨f,f.continuous⟩
    by_contra hne
    have hp := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨j,m,hm,w,hw⟩ := h F _ (half_pos (half_pos hp))
    have h₁ := near hν F j m hm w hw
    have h₂ := near hμ F j m hm w hw
    have he := mul_left_cancel₀ (by exact_mod_cast (drum.pos j).ne' : (drum.T j : ℝ) ≠ 0)
      ((int_base hg hν j w).trans (int_base hg hμ j w).symm)
    rw [he] at h₁
    rw [abs_sub_comm] at h₂
    exact (not_le.mpr (half_lt_self hp)) ((abs_sub_le _ _ _).trans
      ((add_le_add h₁ h₂).trans (by linarith)))
  refine ⟨(Paper.minimal_iff _).mp (full hu (rank_distal (rank hg))),?_⟩
  simp_rw [← Paper.invariant_iff]
  exact hu

end Katznelson.Stack
end
