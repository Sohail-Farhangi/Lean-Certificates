module

public import PMix.BlocksMove
public import PMix.Alignment

/-! # A uniform upper bound on every attainable near-return coefficient -/
@[expose] public section
noncomputable section
open Set PMix.Motion PMix.Cuts MeasureTheory Filter
open scoped Topology Classical
namespace PMix

variable {T : ℝ → ℝ} (hT : MeasurePreserving T μ μ) {E : Set ℝ}
include hT

theorem cost_corr (he : MeasurableSet E) (j : ℕ) :
    μ.real (failAt T (flag E) j) ≤ 2 * (μ.real E - corr T E E j) := by
  have ht := he.preimage (hT.iterate j).measurable
  have h₁ := measureReal_inter_add_sdiff (μ:=μ) (s:=T^[j] ⁻¹' E) he
  have h₂ := measureReal_inter_add_sdiff (μ:=μ) (s:=E) ht
  rw [Set.inter_comm,(hT.iterate j).measureReal_preimage he.nullMeasurableSet] at h₁
  rw [fail_eq,corr]
  exact (measureReal_union_le _ _).trans (by linarith only [h₁,h₂])

theorem AttainsNear.gap {ε r : ℝ} (he : MeasurableSet E)
    (hh : ∀ᶠ j in atTop, ε < μ.real (failAt T (flag E) j))
    (ha : AttainsNear T r) : r ≤ 1 - ε/2 := by
  obtain ⟨q,δ,hq,hd,hn⟩ := ha.choose
  by_contra! hb
  let e := (r - (1 - ε/2))/3
  have ht : 0 < e := by unfold e; linarith

  have hl := eventually_lt_of_lt_liminf ((sub_lt_self r ht).trans_le hn)
    (nearMass_below T q δ univ)
  obtain ⟨j,hj,hj',h₀⟩ := (hl.and ((hq.eventually hh).and
    (nearMass_le_corr hT q hd he ht))).exists
  have hu := nearMass_union hT.measurable q δ he.compl
    (show Disjoint E Eᶜ from disjoint_compl_right)
  rw [union_compl_self] at hu
  rw [hu,Pi.add_apply] at hj
  have h₂ : nearMass T q δ Eᶜ j ≤ μ.real Eᶜ := measureReal_mono inter_subset_left
  rw [probReal_compl_eq_one_sub he] at h₂
  unfold e at h₀ hj
  linarith only [hb,h₀,hj,hj'.trans_le (cost_corr hT he _),h₂]

end PMix
