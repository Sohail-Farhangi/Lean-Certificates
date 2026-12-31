module

public import PMix.FutureTrials

/-! # A calculus of conditional tests for the free product law -/
@[expose] public section
noncomputable section
open PMix.Tree Finset Filter Real
open scoped Classical
namespace PMix.Window

variable {ι : Type*} [Fintype ι] {P : Dictionary ι}
    {E F : List ι → ℕ → List ι → Prop}

def RareTest (P : Dictionary ι) (E : List ι → ℕ → List ι → Prop) :=
  ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ᶠ n : ℕ in atTop, ∀ u : List ι,
    P.iid.ev u.length n (fun w ↦ flagOf (E u n w)) ≤ C * exp (-γ*n)

theorem RareTest.weaken (h : RareTest P E)
    (hf : ∀ u n w, F u n w → E u n w) : RareTest P F := by
  obtain ⟨C,γ,hC,hγ,he⟩ := h
  refine ⟨C,γ,hC,hγ,?_⟩
  filter_upwards [he] with n hn
  intro u
  apply le_trans _ (hn u)
  apply Trials.mono
  intro w _
  by_cases ha : F u n w
  · simp [flagOf,ha,hf _ _ _ ha]
  · simp only [flagOf,ite_eq_right ha]
    split <;> norm_num

theorem RareTest.union (h : RareTest P E) (g : RareTest P F) :
    RareTest P (fun u n w ↦ E u n w ∨ F u n w) := by
  obtain ⟨C,γ,hC,hγ,he⟩ := h
  obtain ⟨D,β,hD,hβ,hf⟩ := g
  refine ⟨C+D,min γ β,by positivity,lt_min hγ hβ,?_⟩
  filter_upwards [he,hf] with n hn hn'
  intro u
  apply le_trans (b := P.iid.ev u.length n (fun w ↦ flagOf (E u n w) + flagOf (F u n w)))
  · apply Trials.mono
    intro w _
    by_cases he : E u n w <;> by_cases hf : F u n w <;> norm_num [flagOf,he,hf]
  rw [Trials.add,add_mul]
  exact add_le_add ((hn u).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (Nat.cast_nonneg n))) hC.le))
    ((hn' u).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (Nat.cast_nonneg n))) hD.le))

def after (E : List ι → ℕ → List ι → Prop) (N L b : ℕ) (v : List ι) : Prop :=
  N ≤ v.length-b ∧ L < v.length-b ∧ E (v.take b) (v.length-b) (v.drop b)

omit [Fintype ι] in
theorem after_append (E : List ι → ℕ → List ι → Prop) (N L : ℕ) (u w : List ι) :
    after E N L u.length (u ++ w) ↔ N ≤ w.length ∧ L < w.length ∧ E u w.length w := by
  simp [after]


theorem RareTest.tests (h : RareTest P E) :
    ∃ T : Tests P (fun _ ↦ False), ∃ N : ℕ, T.bad = after E N := by
  obtain ⟨C,γ,hC,hγ,he⟩ := h
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  refine ⟨⟨C,exp (-γ),hC,exp_pos _,exp_lt_one_iff.mpr (by linarith),after E N,?_⟩,N,rfl⟩
  intro L u l
  rw [P.future_trials,P.trials_free,mul_comm (Avoidance.truncated _ _ _ _)]
  apply mul_le_mul_of_nonneg_left _ (P.mass_nonneg _ _)
  by_cases hl : N ≤ l+1 ∧ L ≤ l
  · rw [Avoidance.truncated,ite_eq_left hl.2,← Real.exp_nat_mul,mul_comm _ (-γ)]
    apply le_trans _ (hN (l+1) hl.1 u)
    apply Trials.mono
    intro w hw
    simp only [flagOf,after_append,hw,hl.1,show L < l+1 by omega,true_and,le_refl]
  apply le_trans (b := P.iid.ev u.length (l+1) (fun _ ↦ 0))
  · apply Trials.mono
    intro w hw
    have hh : ¬after E N L u.length (u ++ w) := by
      rw [after_append,hw]
      omega
    simp [flagOf,hh]
  rw [Trials.const,Avoidance.truncated]
  split <;> positivity

end PMix.Window
