module
public import IET.ReturnLimit
public import IET.ReturnTower

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology
namespace IET.Return.Limit
noncomputable section
open Compress OneLetter

variable {T : ℝ → ℝ} {ι : Type} {b : ℝ} {S : ℕ → Sample T ι b}
    (L : Limit S)

theorem domain (i : ι) : 0 ≤ L.x i ∧ L.x i + L.w i ≤ 1 :=
  ⟨ge_of_tendsto' (L.tx i) (fun n => ((S n).domain i).1),
    le_of_tendsto' ((L.tx i).add (L.tw i)) (fun n => ((S n).domain i).2)⟩

theorem target (i : ι) : 0 ≤ L.y i ∧ L.y i + L.w i ≤ 1 :=
  ⟨ge_of_tendsto' (L.ty i) (fun n => ((S n).target i).1),
    le_of_tendsto' ((L.ty i).add (L.tw i)) (fun n => ((S n).target i).2)⟩

theorem narrow {f : Lp ℂ 2 uniform} {ht : MeasurePreserving T uniform uniform}
    (hl : Live ht f) (hb : 0 < b) (ha : Tendsto (fun n => (S n).size) atTop (𝓝 0))
    (i : ι) : L.w i < 1 := by
  by_contra! hh
  obtain ⟨h₁,h₂⟩ := L.domain i
  obtain ⟨h₃,h₄⟩ := L.target i
  have h₅ : L.x i = 0 := by linarith
  have h₆ : L.y i = 0 := by linarith
  have hc : ∀ᶠ n in atTop, (S n).core i := by
    filter_upwards [(L.tx i).eventually (gt_mem_nhds (show L.x i < 1/8 by linarith)),
      ((L.tx i).add (L.tw i)).eventually
        (lt_mem_nhds (show 7/8 < L.x i + L.w i by linarith))] with n hn hm
    exact Ioo_subset_Ioo hn.le hm.le
  obtain ⟨m,hm⟩ := eventually_atTop.1 hc
  let t (n : ℕ) := m+n
  have th : Tendsto t atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_left _ _) tendsto_id
  choose B he he' he'' using fun n => (S (t n)).tower i (hm _ (Nat.le_add_right m n))
  have hpos : 0 < L.w i := zero_lt_one.trans_le hh
  apply no_towers hl B _ _ (hb.trans_le (L.roof_lower hpos))
  · simp_rw [he, he']
    exact (L.roof hpos).comp th
  · simp_rw [he]
    exact ha.comp th
  · simp_rw [he'']
    have hd := (L.ty i).sub (L.tx i)
    rw [h₅,h₆,sub_zero] at hd
    exact hd.comp th

theorem multiple [Fintype ι] {f : Lp ℂ 2 uniform} {ht : MeasurePreserving T uniform uniform}
    (hl : Live ht f) (hb : 0 < b) (ha : Tendsto (fun n => (S n).size) atTop (𝓝 0)) :
    ∃ i j, 0 < L.w i ∧ 0 < L.w j ∧ i ≠ j := by
  classical
  have hp : ∃ i, 0 < L.w i := by
    by_contra! he
    have h := L.sum
    simp only [fun i => le_antisymm (he i) (L.nonneg i), Finset.sum_const_zero] at h
    exact zero_ne_one h
  obtain ⟨i,hi⟩ := hp
  by_contra! he
  have h := L.sum
  rw [Finset.sum_eq_single i] at h
  · exact (L.narrow hl hb ha i).ne h
  · intro j _ hji
    exact le_antisymm (le_of_not_gt fun hj => hji (he i j hi hj).symm) (L.nonneg j)
  simp

end
end IET.Return.Limit
