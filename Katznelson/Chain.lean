module
public import Katznelson.Advance

/-! A nested sequence of prefixes. Tolerances are differences of
a vanishing error reserve; no bound on long compositions is assumed. -/
@[expose] public section
noncomputable section
namespace Katznelson.Tower
open FiniteRotation Spin

open Filter Topology

structure Chain where
  err : ℕ → ℝ
  pos : ∀ k, 0 < err k
  dec : StrictAnti err
  small : Tendsto err atTop (𝓝 0)
  unit : ∀ u v : Spin, dist u v ≤ err 0 → Near (hopf u) (hopf v)
  A : ℕ → Frame
  base : A 0 = Frame.start
  E : ∀ k, Extension k (err k - err (k+1)) (A k)
  succ : ∀ k, A (k+1) = (E k).next

theorem chain : Nonempty Chain := by
  obtain ⟨δ,hd,hu⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hopf_cont)
    (1/16) (by norm_num)
  let r (k : ℕ) := δ/2 * (1/2:ℝ)^k
  have hp (k : ℕ) : 0 < r k := by unfold r; positivity
  have hm : StrictAnti r := strictAnti_nat_of_succ_lt fun k => by
    have : r (k+1) = r k*(1/2) := by unfold r; rw [pow_succ,mul_assoc]
    rw [this]
    linarith [hp k]
  have hs : Tendsto r atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).const_mul (δ/2)
  let L (k : ℕ) (B : Frame) := Classical.choice
    (Extension.exists_ext B k (sub_pos.mpr (hm (Nat.lt_succ_self k))))
  let A : ℕ → Frame := Nat.rec Frame.start fun k B => (L k B).next
  refine ⟨r,hp,hm,hs,fun u v h j => ?_,A,rfl,fun k => L k (A k),fun _ => rfl⟩
  have hd' : r 0 < δ := by simp [r,hd]
  rw [← Real.dist_eq]
  exact (dist_le_pi_dist _ _ _).trans (hu (h.trans_lt hd')).le

namespace Chain
variable (C : Chain)

def cost (k : ℕ) := C.err k - C.err (k+1)
theorem cost_pos (k : ℕ) : 0 < C.cost k := sub_pos.mpr (C.dec (Nat.lt_succ_self k))
theorem cost_le (k : ℕ) : C.cost k ≤ C.err k := sub_le_self _ (C.pos _).le
theorem grows : StrictMono (fun k => (C.A k).T) :=
  strictMono_nat_of_lt_succ fun k => by
    change (C.A k).T < (C.A (k+1)).T
    rw [C.succ k]
    exact (C.E k).growth

theorem nested {i j : ℕ} (h : i ≤ j) : (C.A i).T ∣ (C.A j).T := by
  induction j,h using Nat.le_induction with
  | base => exact dvd_refl _
  | succ j _ ih => rw [C.succ j]; exact ih.trans (C.E j).divN

end Chain

end Katznelson.Tower
end
