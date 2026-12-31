module

public import PCoeff.FabricInside
public import PMix.FreeCuts
public import PMix.BundleBase

/-! # Overlap transitions at two arbitrary interval orders -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Fabric
open PMix.Rauzy PMix.Sectors PMix.Zip Suspend
variable {k : ℕ} {p : Rows (Fin k)} {i j : Fin k} {x z : Fin k → ℝ}
  {d g t u y : ℝ} {A : List (Fin k)}

namespace Sheet
variable (B : Sheet k)


def Cross (p : Rows (Fin k)) (x : Fin k → ℝ) (i j : Fin k) :=
  max (PMix.Zip.R p x i) (PMix.Zip.L p x j) <
    min (PMix.Zip.R p x i + x i) (PMix.Zip.L p x j + x j)

theorem cross_of (hr : B.R i < B.L j + B.w j) (hl : B.L j < B.R i + B.w i) :
    Cross B.row B.w i j :=
  max_lt (lt_min (lt_add_of_pos_right _ (B.pos i)) hr)
    (lt_min hl (lt_add_of_pos_right _ (B.pos j)))

theorem cross_out (i : Fin k) : ∃ j, Cross B.row B.w i j := by
  have hb : B.R i ∈ base B.w := by
    simpa only [base,W,add_zero] using B.right_inside (i:=i) (u:=0) ⟨le_rfl,B.pos i⟩
  obtain ⟨j,hj⟩ := B.valid.top_cover hb
  exact ⟨j,B.cross_of hj.2 (hj.1.trans_lt (lt_add_of_pos_right _ (B.pos i)))⟩

theorem cross_pair (hf : FreeCuts B.row B.w) (hj : j ≠ B.a) :
    ∃ i, Cross B.row B.w i (B.left.symm j) ∧ Cross B.row B.w i j := by
  have hb : B.L j ∈ base B.w := by
    simpa only [base,W,add_zero] using B.inside (i:=j) (u:=0) ⟨le_rfl,B.pos j⟩
  have ht : B.L j ∈ Ico 0 (spanLen B.row.bottom B.w) := by
    rw [spanLen_full B.valid.2.1 (fun j ↦ (B.valid.2.2 j).2)]
    exact hb
  obtain ⟨i,_,hi⟩ := piece_exists B.valid.2.1 ht
  have hh := B.room.pos.trans_le (B.room.left j hj)
  have h₀ : B.R i < B.L j := lt_of_le_of_ne hi.1 fun h ↦
    hf _ hb hh ⟨i,h.symm⟩ 0 ⟨j,rfl⟩
  have hp : B.left.symm j ≠ B.b := by
    intro he
    exact hj (by rw [← B.left.apply_symm_apply j,he,B.left_end])
  have he := B.step hp
  rw [Equiv.apply_symm_apply] at he
  have hl : B.L (B.left.symm j) < B.L j := by
    exact (lt_add_of_pos_right _ (B.pos _)).trans_eq he.symm
  refine ⟨i,B.cross_of ?_ (hl.trans hi.2),B.cross_of
    (h₀.trans (lt_add_of_pos_right _ (B.pos _))) hi.2⟩
  rwa [← he]

theorem cross_forces (hf : FreeCuts B.row B.w)
    (c z : Fin k → ℂ) (hc : ∀ i, ‖c i‖ = 1) (hz : ∀ i, ‖z i‖ = 1)
    (he : ∀ i j, Cross B.row B.w i j → c i = z i * c j) (i : Fin k) : z i = 1 := by
  have h₀ (l : Fin k) : c l = c B.a := by
    by_contra hn
    classical
    let S := Finset.univ.filter fun j ↦ c j ≠ c B.a
    obtain ⟨j,hj,hm⟩ := Finset.exists_min_image S B.L ⟨l,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩⟩
    have hj := (Finset.mem_filter.mp hj).2
    have hj' : j ≠ B.a := fun e ↦ hj (congrArg c e)
    obtain ⟨m,ha,hb⟩ := B.cross_pair hf hj'
    have hl : z m ≠ 0 := by intro h; simpa [h] using hz m
    have hh := mul_left_cancel₀ hl ((he m _ hb).symm.trans (he m _ ha))
    have ht := hm (B.left.symm j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun e ↦ hj (hh.trans e)⟩)
    have hp : B.left.symm j ≠ B.b := by
      intro e
      exact hj' (by rw [← B.left.apply_symm_apply j,e,B.left_end])
    have h := B.step hp
    rw [Equiv.apply_symm_apply] at h
    exact ht.not_gt ((lt_add_of_pos_right _ (B.pos _)).trans_eq h.symm)
  obtain ⟨j,hj⟩ := B.cross_out i
  have h₁ : c j ≠ 0 := by intro h; simpa [h] using hc j
  apply mul_right_cancel₀ h₁
  rw [← he i j hj,one_mul,h₀ i,h₀ j]

theorem Cross.persists {u : ℕ → Fin k → ℝ} (he : Cross p x i j)
    (h : Tendsto u atTop (𝓝 x)) :
    ∃ a b, a < b ∧ ∀ᶠ m in atTop, PMix.Zip.R p (u m) i ≤ a ∧ b ≤ PMix.Zip.R p (u m) i+u m i ∧
      PMix.Zip.L p (u m) j ≤ a ∧ b ≤ PMix.Zip.L p (u m) j+u m j := by
  obtain ⟨a,ha,h₁⟩ := exists_between he
  obtain ⟨b,hb,h₂⟩ := exists_between h₁
  have hr : Tendsto (fun m ↦ PMix.Zip.R p (u m) i) atTop (𝓝 (PMix.Zip.R p x i)) :=
    (PMix.Reversal.Figure.position_cont p.bottom i).continuousAt.tendsto.comp h
  have hl : Tendsto (fun m ↦ PMix.Zip.L p (u m) j) atTop (𝓝 (PMix.Zip.L p x j)) :=
    (PMix.Reversal.Figure.position_cont p.top j).continuousAt.tendsto.comp h
  obtain ⟨hri,hlk⟩ := max_lt_iff.mp ha
  obtain ⟨hi,hk⟩ := lt_min_iff.mp h₂
  refine ⟨a,b,hb,?_⟩
  filter_upwards [hr.eventually (gt_mem_nhds hri),hl.eventually (gt_mem_nhds hlk),
    (hr.add (tendsto_pi_nhds.mp h i)).eventually (lt_mem_nhds hi),
    (hl.add (tendsto_pi_nhds.mp h j)).eventually (lt_mem_nhds hk)] with j hj hk' hu hv
  exact ⟨le_of_lt hj,le_of_lt hu,le_of_lt hk',le_of_lt hv⟩


end Sheet

end Fabric

end PMix.Fixed
