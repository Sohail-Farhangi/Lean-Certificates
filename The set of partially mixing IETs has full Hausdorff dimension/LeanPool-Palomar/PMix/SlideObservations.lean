module

public import PMix.SlideUnique
public import PMix.SlideMark

/-! # Planar observations of a marked point at finer and finer scales -/
@[expose] public section
noncomputable section
namespace PMix.Reversal.Atlas
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.L.m} {δ : ℝ} {D : Settings U.family.A}

open MeasureTheory PMix.Zip
open PMix.Slicing
namespace Path
variable (P : U.Path ω) (A : U.Admitted ω D δ)


def observation (j : ℕ) : (P.rows A 0).Points → ℝ × ℝ :=
  (P.rows A 0).read ∘ Return.unwrap (P.rows A 0) (P.rows A j) (P.scale j) ∘
    (P.rows A j).mark ∘ ((P.from_start A j).invert (P.rows A 0) (P.rows A j)).symm

theorem obs_meas (j : ℕ) : Measurable (P.observation A j) :=
  (P.rows A 0).read_meas.comp ((Return.borel _ _ _).comp ((P.rows A j).mark_meas.comp
    ((P.from_start A j).invert (P.rows A 0) (P.rows A j)).symm.measurable))

theorem obs_tends (p : (P.rows A 0).Points) :
    Tendsto (fun j ↦ P.observation A j p) atTop (𝓝 ((P.rows A 0).read p)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun i ↦ dist_nonneg) (f := fun j ↦
    dist (P.observation A j p) ((P.rows A 0).read p))
    (g := fun j ↦ P.scale j * δ⁻¹) (fun j ↦ ?_) ?_
  · let E := (P.from_start A j).invert (P.rows A 0) (P.rows A j)
    have hh := (P.from_start A j).mark_dist (P.rows A 0) (P.rows A j)
      (b := δ⁻¹) (A.bounds (P.pt j)).1.1.2 (E.symm p)
    have he : Return.unwrap (P.rows A 0) (P.rows A j) (P.scale j) (E.symm p) = p :=
      E.apply_symm_apply p
    rw [he] at hh
    exact hh
  · simpa using (P.tends A).mul_const δ⁻¹

end Path
end PMix.Reversal.Atlas
