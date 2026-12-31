module

public import PCoeff.LimitLoss

/-! # Reducing the lower pressure obligation to calibrated coding -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

variable {k : ℕ} {u v : ℝ} {g : Bool} {π : Equiv.Perm (Fin k)}

open Pressure Radial Radial.Charts

namespace Section
variable (S : Section k) (R : Orders k)

/-- Fixed chart, tilt interval and order; schedules and comparison
constants may vary with the required error. -/
def Calibration (A : Charts S.gauge k) (π : Equiv.Perm (Fin k)) (g : Bool) :=
  ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ p ∈ Ico S.gauge.a S.gauge.b,
    Enough S.gauge (S.tests u) p →
      ∀ᶠ ε in 𝓝[>] (0:ℝ), Nonempty (Model A p ε (lengths π g (both u)))

theorem from_models (hk : 1 ≤ k) (hπ : π ∈ R) (A : Charts S.gauge k)
    (h : S.Calibration A π g) : S.Insert R g := by
  obtain ⟨M,hM⟩ := depth_exists A
  obtain ⟨l,hl,hL⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (tilt_eventual S.gauge M)
  refine ⟨l,hl,?_⟩
  filter_upwards [h] with u hu p hp he hen
  have ht : Tilt S.gauge M p := hL ⟨he,hp.2⟩
  have hd := (models_dimension hk hM ht (hu p hp hen)).trans (order_le hπ)
  have hn : inClass R g (both u) ≠ ∞ :=
    ne_of_lt (class_le.trans_lt (lt_top_iff_ne_top.mpr (D_ne_top hk)))
  have h' := ENNReal.toReal_mono hn hd
  rw [ENNReal.toReal_ofReal'] at h'
  exact (le_max_left _ _).trans h'

end Section

end PMix.Fixed
