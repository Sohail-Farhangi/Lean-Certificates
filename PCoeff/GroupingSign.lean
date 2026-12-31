module

public import PCoeff.GroupingEscape
public import PMix.SignBlock
public import PMix.TrialsReverse
public import PMix.Pivot

/-! # Uniform chance of a strict sign after one block -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Tree Matrix Filter
open scoped Matrix Classical
namespace PMix.Window

variable {k : ℕ} {δ : ℝ} {ι : Type*} [Fintype ι] {A : ι → Square k} {v : Row k}
    {P : Dictionary ι} {h : Row k}

structure Active (P : Dictionary ι) (A : ι → Square k) (δ : ℝ) : Prop where
  rich : Wide A δ
  reset : ∀ i x, (∀ j, 0 ≤ x j) → Spread (x ᵥ* A i) δ

theorem Active.one_sign (q : Active P A δ) :
    ∃ L : ℕ, 0 < L ∧ ∃ p : ℝ, 0 < p ∧ ∀ (j : ℕ) (v : Row k), v ≠ 0 →
      P.iid.ev j L (mixed A v) ≤ Real.exp (-p) * flagOf (¬ Signed v) := by
  obtain ⟨L,hL,he⟩ := q.rich.sign_length P.period (q.reset P.period)
  obtain ⟨r,hr,hr'⟩ := P.min_weight
  refine ⟨L,hL,r^L,by positivity,?_⟩
  intro j v hv
  by_cases hs : Signed v
  · rw [flagOf,ite_eq_right (not_not.mpr hs),mul_zero]
    exact (P.iid.congr (g := fun _ ↦ 0) (fun w _ ↦ by
      simp [mixed,flagOf,hs.mul (Admissible.words q.rich.adm w)])).le.trans_eq (P.iid.const ..)
  rw [flagOf,ite_eq_left hs,mul_one]
  obtain ⟨w,hw,hsg⟩ := he v hv
  let good := fun u ↦ flagOf (Signed (multiply A u *ᵥ v))
  have hl := P.single_lower hr hr' j w good (fun u ↦ by
    unfold good flagOf; split <;> norm_num) (by simp [good,flagOf,hsg])
  rw [hw] at hl
  have hh : P.iid.ev j L (mixed A v) + P.iid.ev j L good = 1 := by
    rw [← Trials.add]
    refine Eq.trans (P.iid.congr (g := fun _ ↦ 1) ?_) (P.iid.const ..)
    intro u _
    by_cases hu : Signed (multiply A u *ᵥ v) <;> simp [good,mixed,flagOf,hu]
  linarith only [hl,hh,Real.add_one_le_exp (-(r^L))]


theorem Active.rare_sign (q : Active P A δ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n : ℕ in atTop, ∀ (j : ℕ) (v : Row k), v ≠ 0 →
      P.iid.ev j n (mixed A v) ≤ Real.exp (-γ*n) := by
  obtain ⟨L,hL,p,hp,he⟩ := q.one_sign
  have hl : 0 < (L:ℝ) := by exact_mod_cast hL
  refine ⟨p/(2*L),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop L] with n hn
  intro j v hv
  have hb (N m : ℕ) (hm : L * N ≤ m) (b : ℕ) :
      P.iid.ev b m (mixed A v) ≤ Real.exp (-p)^N := by
    induction N generalizing m b with
    | zero =>
      rw [pow_zero]
      refine le_trans (P.iid.mono (g := fun _ ↦ 1) ?_) (P.iid.const ..).le
      intro w _
      unfold mixed flagOf
      split <;> norm_num
    | succ N ih =>
      rw [Nat.mul_succ] at hm
      rw [← Nat.add_sub_of_le (show L ≤ m by omega),P.iid.reverse_split,pow_succ']
      apply le_trans _ (mul_le_mul_of_nonneg_left (ih (m-L) (by omega) (b+L))
        (Real.exp_pos _).le)
      rw [← Trials.scale]
      apply Trials.mono
      intro w _
      have hu := col_ne (Admissible.words q.rich.adm w).unit hv
      refine le_trans (P.iid.mono ?_) (he b _ hu)
      intro u _
      simp only [mixed,multiply_append,← mulVec_mulVec,le_refl]
  have hn' : (n:ℝ) ≤ 2 * L * ((n/L:ℕ):ℝ) := by exact_mod_cast (block_count hL hn).2
  apply (hb _ n (Nat.mul_div_le n L) j).trans
  rw [← Real.exp_nat_mul,Real.exp_le_exp]
  field_simp
  linarith only [hn']

end PMix.Window
