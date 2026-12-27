module
public import Revision.ACWord

/-! Choosing a globally bounded measurable representative does not restrict the input L-infinity class. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Degree Clock Weight

variable {Z : Process}

theorem bounded_signal (f : Lp ℂ ∞ Z.μ) :
    ∃ g : Signal Z, g.val =ᵐ[Z.μ] (f : Z.Y → ℂ) := by
  have h := (Lp.memLp f).eLpNorm_lt_top
  rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable f)] at h
  obtain ⟨c,hc⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.mp h
  have hm := (Lp.stronglyMeasurable f).measurable
  refine ⟨⟨fun x => if ‖f x‖ ≤ (c:ℝ) then f x else 0,
    Measurable.ite (measurableSet_le hm.norm measurable_const) hm measurable_const,
    c,fun x => ?_⟩,?_⟩
  · split
    · assumption
    simp
  have hh : ∀ᵐ x ∂Z.μ, ‖f x‖₊ ≤ c := hc
  filter_upwards [hh] with x hx
  exact ite_eq_left (NNReal.coe_le_coe.mpr hx)

def rep (f : Lp ℂ ∞ Z.μ) : Signal Z := (bounded_signal f).choose

theorem rep_ae (f : Lp ℂ ∞ Z.μ) (j : ℤ) :
    ∀ᵐ x ∂Z.μ, (rep f) (Z.R j x) = f (Z.R j x) :=
  (Z.mp j).quasiMeasurePreserving.ae (bounded_signal f).choose_spec


end Katznelson.Lifting.Averaging
end
