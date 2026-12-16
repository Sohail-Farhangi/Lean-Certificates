module
public import Katznelson.Layout

/-! The spacer lemma, including uniformity in the initial phase. -/
@[expose] public section
noncomputable section
namespace Katznelson.Spacer
open MeasureTheory Finset
open scoped ENNReal

theorem spacer {δ α : ℝ} (hd : 0 < δ) (ha : 0 < α) :
    ∃ (m : ℕ) (r : Torus → Spin), 2 ≤ m ∧ Good r m δ α := by
  classical
  obtain ⟨k,⟨C⟩⟩ := cells hd
  obtain ⟨γ,hγ,hγ'⟩ := exists_between (show max 0 (1-α) < 1 by
    rw [max_lt_iff]; constructor <;> linarith)
  obtain ⟨hγ,hga⟩ := max_lt_iff.mp hγ
  obtain ⟨ε,p,hε,hsep⟩ := dwell C hγ hγ'
  let B (i : Fin k) := arc (p i) (p i + γ*C.weight i + ε)
  obtain ⟨r,hr,he⟩ := interpolate B (fun _ => closed_arc _ _) hsep C.point
  obtain ⟨ρ,hρ,hc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hr) δ hd
  obtain ⟨m,hm⟩ := exists_nat_gt (max 1 (1/min ε ρ))
  obtain ⟨hm,hm'⟩ := max_lt_iff.mp hm
  have hm₂ : 2 ≤ m := by exact_mod_cast hm
  have hs : 1/(m:ℝ) < min ε ρ := (div_lt_iff₀ (by positivity)).mpr
    (by rw [mul_comm]; exact (div_lt_iff₀ (by positivity)).mp hm')
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hs
  refine ⟨m,r,hm₂,hr,fun t u hu => hc ?_,fun t => ?_⟩
  · rw [dist_eq_norm,add_sub_cancel_left]
    exact hu.trans_lt h₂
  have hg (i : Fin k) : (m:ℝ)*(γ*C.weight i) < (landing m t (B i)).card := by
    have hw : C.weight i ≤ 1 :=
      (single_le_sum (f := C.weight) (fun _ _ => measureReal_nonneg)
        (mem_univ i)).trans C.weights.le
    exact many (by omega) t (mul_nonneg hγ.le measureReal_nonneg)
      ((mul_le_of_le_one_right hγ.le hw).trans_lt hγ')
      (add_le_add_right h₁.le _)
  have hp (i : Fin k) : 0 < (landing m t (B i)).card := by
    have h : (0:ℝ) ≤ m*(γ*C.weight i) :=
      mul_nonneg (by positivity) (mul_nonneg hγ.le measureReal_nonneg)
    exact_mod_cast (h.trans_lt (hg i))
  let S : C.Slots γ (fun l : Fin m => r (t+l.val • root m)) :=
    ⟨by omega,hγ,fun i => landing m t (B i),hp,
      fun i j h => disjoint_left.mpr (fun _ hi hj => Set.disjoint_left.mp (hsep h)
        (mem_filter.mp hi).2 (mem_filter.mp hj).2),
      fun i => by rw [mul_assoc]; exact (hg i).le,
      fun i l hl => he i _ (mem_filter.mp hl).2⟩
  exact S.coupled (by linarith)

end Katznelson.Spacer
end
