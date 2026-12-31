module

public import PCoeff.Section

/-! # Passing to the critical exponent from each side -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

variable {k : ℕ} {u v : ℝ} {g : Bool} {π : Equiv.Perm (Fin k)}
open Pressure
namespace Section
variable (S : Section k) (R : Orders k)


theorem upper (hk : 1 ≤ k) (h : S.Cover R) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), (inClass R false (pm u)).toReal ≤ rhs (k:=k) (S.p u) := by
  filter_upwards [S.data.cuts,h] with u hc hu
  have hp : S.p u ∈ Icc S.gauge.a S.gauge.b := hc.loc.2.1
  have ht := class_bound R false (pm u) hk
  by_contra! hn
  have hx : S.p u < S.gauge.b := by
    rw [S.top]
    unfold rhs at hn
    linarith
  let e := min (S.gauge.b - S.p u) ((inClass R false (pm u)).toReal - rhs (k:=k) (S.p u))
  have he : 0 < e := lt_min (sub_pos.mpr hx) (sub_pos.mpr hn)
  have h₁ : S.p u < S.p u + e := lt_add_of_pos_right _ he
  have h₂ : S.p u + e ≤ S.gauge.b :=
    add_le_of_le_sub_left (min_le_left _ _)
  have hh := hu _ ⟨hp.1.trans h₁.le,h₂⟩ (hc.above _ ⟨h₁,h₂⟩)
  have h₃ : e ≤ (inClass R false (pm u)).toReal - rhs (k:=k) (S.p u) := min_le_right _ _
  unfold rhs at *
  linarith

theorem lower (h : S.Insert R g) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), rhs (k:=k) (S.p u) ≤ (inClass R g (both u)).toReal := by
  obtain ⟨l,hl,hi⟩ := h
  filter_upwards [S.data.cuts,hi,S.data.approaches.eventually (lt_mem_nhds hl)] with u hc hu h₀
  have hp : S.p u ∈ Icc S.gauge.a S.gauge.b := hc.loc.2.1
  by_contra! hn
  have ht : max l S.gauge.a < S.p u := max_lt h₀ hc.loc.1
  obtain ⟨p,hp',hr⟩ := exists_between
    (max_lt ht (show S.p u - (rhs (k:=k) (S.p u) - (inClass R g (both u)).toReal) < S.p u from
      sub_lt_self _ (sub_pos.mpr hn)))
  obtain ⟨hmax,hp''⟩ := max_lt_iff.mp hp'
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hmax
  have hh := hu p ⟨h₂.le,hr.trans_le hp.2⟩ h₁ (hc.below _ ⟨h₂.le,hr⟩)
  unfold rhs at *
  linarith

end Section
end PMix.Fixed
