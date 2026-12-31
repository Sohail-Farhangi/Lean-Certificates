module

public import PCoeff.Peak
public import PCoeff.FlagCut
public import PCoeff.FlatExcept

/-! # Each maximal order admits a discontinuity with both flags priced -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

variable {k : ℕ} {u v : ℝ} {g : Bool} {π : Equiv.Perm (Fin k)}
namespace Peak
open PMix.Fixed.Order Return PMix.Rauzy
open scoped Classical


structure Split (π : Equiv.Perm (Fin k)) extends Mark k where
  earlier : Reach row (initial π)
  bent : Bent row
  swept : Swept row L

theorem split_exists (hk : 4 ≤ k) (h : Full π) : Nonempty (Split π) := by
  obtain ⟨r,hr,he⟩ := representative π (by omega) (relevant hk h)
  obtain ⟨A,J,C,hc,hs⟩ := swept_exists (by omega) hr
  rcases flat_or_bent hr with hf|hb
  · have hh : lengths π false hasPM ⊆ exceptional r A J := by
      intro y hy
      exact flat_except C hr hf he hy.1 (by rw [initial_iet]; exact hy.2.2)
    obtain ⟨δ,hδ,hδ',hm⟩ := C.ex_dim
    have ht := (dimH_mono hh).trans hm
    rw [h] at ht
    have hl := ENNReal.toReal_mono ENNReal.ofReal_ne_top ht
    rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hδ'.le),ENNReal.toReal_natCast] at hl
    change ambient k ≤ _ at hl
    linarith
  exact ⟨⟨⟨r,A,J,hr,C,hc⟩,he,hb,hs⟩⟩

end Peak

end PMix.Fixed
