module

public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import PMix.TwistTests

/-! # A separated family is null, without measurable selection -/
@[expose] public section
noncomputable section
namespace PMix.Twist
open MeasureTheory Filter Set PMix.Components PMix.Sectors
open scoped Topology
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {m : Measure X} {ν : Measure (X × X)} {T : Motion X}


theorem sparse_fibres {Z : Type*} [MetricSpace Z] [TopologicalSpace.SeparableSpace Z]
    (E : X → Z → Prop) {r : ℝ} (hr : 0 < r)
    (h : ∀ᵐ x ∂m, ∀ᵐ y ∂m, ∀ u v, E x u → E y v → r ≤ dist u v) :
    ∀ᵐ x ∂m, ∀ u, ¬ E x u := by
  obtain ⟨s,hs,hd⟩ := TopologicalSpace.exists_countable_dense Z
  have : Countable s := hs.to_subtype
  have ha (a : s) : ∀ᵐ x ∂m, ∀ u, E x u → r/2 ≤ dist u a.val := by
    by_contra hn
    have hf := (show ∃ᶠ x in ae m, ¬ ∀ u, E x u → r/2 ≤ dist u a.val from
      not_eventually.mp hn)
    obtain ⟨x,hx,h₀⟩ := (hf.and_eventually h).exists
    push Not at hx
    obtain ⟨u,hu,hl⟩ := hx
    obtain ⟨y,hy,h₁⟩ := (hf.and_eventually h₀).exists
    push Not at hy
    obtain ⟨v,hv,hk⟩ := hy
    have ht := (h₁ _ _ hu hv).trans (dist_triangle u a.val v)
    rw [dist_comm a.val] at ht
    linarith
  filter_upwards [ae_all_iff.mpr ha] with x hx
  intro u hu
  obtain ⟨a,ht,ha⟩ := Metric.dense_iff.mp hd u _ (half_pos hr)
  exact (hx ⟨a,ha⟩ u hu).not_gt (by rwa [Metric.mem_ball,dist_comm] at ht)

theorem phase_dist [IsFiniteMeasure m] {f g : X → ℂ} (hf : IsPhase f) (hg : IsPhase g) :
    dist ((hf.int (m:=m)).toL1 f) ((hg.int (m:=m)).toL1 g) =
      ∫ x, ‖f x - g x‖ ∂m := by
  rw [dist_eq_norm,← Integrable.toL1_sub,Integrable.norm_toL1_eq_lintegral_enorm]
  exact (integral_norm_eq_lintegral_enorm (μ:=m) (hf.1.sub hg.1).aestronglyMeasurable).symm

end PMix.Twist
