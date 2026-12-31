module

public import PCoeff.PeakReady

/-! # The pressure upper bound for the whole level set -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

variable {k : ℕ} {u v : ℝ} {g : Bool} {π : Equiv.Perm (Fin k)}
namespace Peak
open PMix.Fixed.Order Return PMix.Rauzy
open scoped Classical


theorem upper (hk : 4 ≤ k) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), P k false u ≤ pressureDim (sections hk) u := by
  have hh := eventually_all.mpr (fun i ↦ (sections hk i).upper _ (by omega) (covers hk i))
  filter_upwards [hh,winner (family hk) hk (member hk)] with u hu hw
  obtain ⟨i,hi⟩ := hw
  have hn := ne_top_of_le_ne_top (P_ne_top (by omega : 1 ≤ k)) hi.ge
  rw [hi]
  exact ((ENNReal.ofReal_toReal hn).symm.le.trans (ENNReal.ofReal_le_ofReal (hu i))).trans
    (le_iSup (fun i ↦ ENNReal.ofReal (Section.rhs (k:=k) ((sections hk i).p u))) i)

end Peak

end PMix.Fixed
