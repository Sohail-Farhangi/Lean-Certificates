module

public import PCoeff.IncidenceSupply

/-! # Finite measures concentrating along the incidence locus -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Incidence
open Metric Radial
open scoped Classical
variable {k : ℕ} {x y z v w : Space k} {f g : Space k →L[ℝ] ℝ}
  {a b c d r s t u C D K L M R S U V ε : ℝ}
  {μ ν : Measure (Space k)} {E F X Y : Set (Space k)}

variable {B : Kernel k}

variable {i j m n : ℕ}

variable {P G H : Kernel k} {δ : ℝ}


def fog (μ ν : Measure (Space k)) (B : Kernel k) (n : ℕ) :=
  (μ.prod ν).withDensity fun z ↦ ENNReal.ofReal (sample B (width n) z)

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem fog_rect (hE : MeasurableSet E) (hF : MeasurableSet F) :
    (fog μ ν B n).real (E ×ˢ F) = mass (μ.restrict E) (ν.restrict F) B (width n) := by
  rw [measureReal_def,fog,withDensity_apply _ (hE.prod hF),← Measure.prod_restrict,
    mass,integral_eq_lintegral_of_nonneg_ae _ (sample_cont _ _).aestronglyMeasurable]
  exact Eventually.of_forall fun _ ↦ tent_nn _ _

theorem fog_total (μ ν : Measure (Space k)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (B : Kernel k) (n : ℕ) :
    (fog μ ν B n).real univ = mass μ ν B (width n) := by
  simpa using fog_rect (μ:=μ) (ν:=ν) (B:=B) (n:=n) MeasurableSet.univ MeasurableSet.univ

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
theorem fog_ae (hX : Cloud μ X D ε R) (hY : Cloud ν Y D ε R) :
    ∀ᵐ z ∂fog μ ν B n, z ∈ X ×ˢ Y ∧ |B z.1 z.2| < width n := by
  apply (ae_withDensity_iff (sample_cont B (width n)).measurable.ennreal_ofReal).mpr
  have hp : ∀ᵐ z ∂μ.prod ν, z ∈ X ×ˢ Y :=
    (Measure.quasiMeasurePreserving_fst.ae hX.support).and
      (Measure.quasiMeasurePreserving_snd.ae hY.support)
  filter_upwards [hp] with z hz he
  refine ⟨hz,lt_of_not_ge fun hn ↦ he ?_⟩
  rw [sample,tent_zero hn,ENNReal.ofReal_zero]

end Incidence

end PMix.Fixed
