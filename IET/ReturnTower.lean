module
public import IET.ReturnNormalized
public import IET.LiveSmall
public import IET.OneLetterChart

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology
namespace IET.Return
noncomputable section
open Compress OneLetter

variable {T : ℝ → ℝ} {ι : Type} {b : ℝ}

theorem no_towers {f : Lp ℂ 2 uniform} {ht : MeasurePreserving T uniform uniform}
    (hl : Live ht f)
    (B : ℕ → Tower T) (ha : Tendsto (fun n => (B n).a) atTop (𝓝 0))
    (he : Tendsto (fun n => (B n).e) atTop (𝓝 0))
    {r : ℝ} (hr : 0 < r)
    (harea : Tendsto (fun n => (B n).a * (B n).h) atTop (𝓝 r)) :
    False := by
  have := uniform_prob
  have hh : Tendsto (fun n => (B n).h) atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    have hsmall : Tendsto (fun n => (B n).a * (k : ℝ)) atTop (𝓝 0) := by
      simpa using ha.mul_const (k : ℝ)
    filter_upwards [hsmall.eventually (gt_mem_nhds (half_pos hr)),
      harea.eventually (lt_mem_nhds (half_lt_self hr))] with n hn hm
    exact Nat.cast_le.mp (le_of_mul_le_mul_left (hn.trans hm).le (B n).ha)
  have hz : Tendsto (fun n => uniform.real (B n).block) atTop (𝓝 0) := by
    apply hl.small_returns (fun n => (B n).block_measurable) hh
    intro k δ hδ
    have hunit : Tendsto (fun n => (k : ℝ) * |(B n).e|) atTop (𝓝 0) := by
      simpa using he.abs.const_mul (k : ℝ)
    have hphys : Tendsto (fun n => |(B n).a * ((k : ℝ) * (B n).e)|) atTop (𝓝 0) := by
      simpa using (ha.mul (he.const_mul (k : ℝ))).abs
    filter_upwards [hunit.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/8)),
      hphys.eventually (gt_mem_nhds hδ)] with n hu hp
    refine Eventually.of_forall fun x hx => ?_
    rw [(B n).displacement k hu hx, Real.dist_eq, add_sub_cancel_left]
    exact hp
  simp_rw [uniform, restrict_Ioo_eq_restrict_Ico, Tower.block_mass] at hz
  exact (half_pos hr).ne' (tendsto_nhds_unique (harea.div_const 2) hz)

def Sample.core (S : Sample T ι b) (i : ι) :=
  Ioo (1/8 : ℝ) (7/8) ⊆ Ioo (S.x i) (S.x i + S.width i)

theorem Sample.tower (S : Sample T ι b) (i : ι) (hc : S.core i) :
    ∃ B : Tower T, B.a = S.size ∧ B.h = S.height i ∧ B.e = S.y i - S.x i := by
  let u (j : ℕ) := T^[j] (S.coord (1/2)) - S.size*(1/2)
  have hu (z : ℝ) : u 0 + S.size*z = S.coord z := by
    simp [u,coord]
  have hcell (z : ℝ) (hz : z ∈ Ioo (1/8 : ℝ) (7/8)) :
      S.coord z ∈ cell (S.pair i) := (S.coord_mem i z).mpr (hc hz)
  have hlev (j : ℕ) (hj : j < S.height i) (z : ℝ) (hz : z ∈ Ioo (1/8 : ℝ) (7/8)) :
      T^[j] (u 0 + S.size*z) = u j + S.size*z := by
    obtain ⟨d,hd⟩ := S.D.level _ (S.mem i) _ hj.le
    rw [hu,hd _ (hcell z hz)]
    unfold u
    rw [hd _ (hcell (1/2) ⟨by norm_num,by norm_num⟩)]
    unfold coord
    ring
  refine ⟨⟨Ioo S.u S.v, S.size, S.pos, S.height i, u, S.y i - S.x i,
    hlev, ?_, ?_, ?_, ?_⟩, rfl,rfl,rfl⟩
  · intro j hj z hz
    rw [← hlev j hj z hz,hu]
    exact Ioo_subset_Ico_self ((S.D.first _ (S.mem i) _ (hcell z hz)).reg _ hj).1
  · intro z hz
    rw [hu]
    exact (S.D.first _ (S.mem i) _ (hcell z hz)).hit
  · intro j hj hj' z hz
    rw [hu]
    exact (S.D.first _ (S.mem i) _ (hcell z hz)).avoids j hj hj'
  · intro z hz
    rw [hu,hu]
    exact S.translation i (hc hz)

end
end IET.Return
