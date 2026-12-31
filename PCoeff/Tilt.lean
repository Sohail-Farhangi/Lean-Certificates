module

public import PCoeff.ClassFormula
public import PCoeff.Loss

/-! # Converting pressure tests at d minus twice the proposed loss -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

variable {k : ℕ} {u v : ℝ} {g : Bool} {π : Equiv.Perm (Fin k)}
open Pressure
namespace Section
variable (S : Section k) (R : Orders k)


def belowOne (t : ℝ) : Prop :=
  ∀ᶠ u in 𝓝[>] (0:ℝ), ∃ n : ℕ, 0 < n ∧
    S.gauge.highZ (S.tests u).allow ((k:ℝ)-2*t*scale k u) n < 1

def aboveOne (t : ℝ) : Prop :=
  ∀ᶠ u in 𝓝[>] (0:ℝ), ∃ n : ℕ, 0 < n ∧
    1 < S.gauge.Z (S.tests u).safe ((k:ℝ)-2*t*scale k u) n

variable {t c : ℝ}

theorem tilt_mem (hk : 4 ≤ k) (ht : 0 < t) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), (k:ℝ)-2*t*scale k u ∈ Ico S.gauge.a S.gauge.b := by
  have ha := S.gauge.ab
  rw [S.top] at ha
  filter_upwards [(tilt_tends hk t).eventually (lt_mem_nhds ha),unit_small] with u h hu
  exact ⟨h.le,(sub_lt_self _ (mul_pos (by positivity) (scale_pos k hu))).trans_eq S.top.symm⟩

theorem upper_loss (hk : 4 ≤ k) (hu : S.Cover R)
    (hh : ∀ t, 0 < t → t < c → S.belowOne t) :
    AtLeast k (fun u ↦ inClass R false (pm u)) c := by
  intro t ht htc
  filter_upwards [S.tilt_mem hk ht,S.data.estimates,S.data.root_spec,
    hh t ht htc,S.upper R (by omega) hu] with u hm he hr ha hb
  have hp := (he.estimate _ (Ico_subset_Icc_self hm)).negative.mpr ha
  have hl : S.p u < (k:ℝ)-2*t*scale k u := by
    by_contra! hn
    have h' := he.strict.antitoneOn (Ico_subset_Icc_self hm) hr.1 hn
    exact hp.not_ge (hr.2.symm.trans_le h')
  apply hb.trans
  unfold rhs
  linarith

theorem lower_loss (hk : 4 ≤ k) (hc : 0 < c) (hi : S.Insert R g)
    (hh : ∀ t, c < t → S.aboveOne t) :
    AtMost k (fun u ↦ inClass R g (both u)) c := by
  intro t ht
  filter_upwards [S.tilt_mem hk (hc.trans ht),S.data.estimates,S.data.root_spec,
    hh t ht,S.lower R hi] with u hm he hr ha hb
  have hp := (he.estimate _ (Ico_subset_Icc_self hm)).positive.mpr ha
  have hl : (k:ℝ)-2*t*scale k u < S.p u := by
    by_contra! hn
    have h' := he.strict.antitoneOn hr.1 (Ico_subset_Icc_self hm) hn
    exact hp.not_ge (h'.trans_eq hr.2)
  refine le_trans ?_ hb
  unfold rhs
  linarith

end Section
end PMix.Fixed
