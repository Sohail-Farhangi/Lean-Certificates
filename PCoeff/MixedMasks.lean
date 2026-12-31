module

public import PCoeff.MixedRecurrence

/-! # Summing over all checkpoint masks, including the initial delay -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Tree Finset
open scoped Classical
namespace PMix.Window.Mixed.Harness

variable {k : ℕ} {ι : Type*} [Fintype ι] {P : Trials ι} {A : ι → Square k}
  {δ : ℝ} (Q : Harness P A δ) {h : Row k} {S : Set ℝ} {r N : ℕ}

def valid (r N : ℕ) (J : Finset ℕ) : Prop :=
  0 ∉ J ∧ N ∉ J ∧ ∀ i, 0 < i → i < N → i ∉ J → r ≤ Q.m*i

def score (hs : Q.Seed h S r) (N : ℕ) (J : Finset ℕ) (w : List ι) :=
  if hv : Q.valid r N J then
    (Run.hit (Q := Q) ⟨h,S,r,N,J,hs,hv.2.2⟩ w)
  else 0

def sumScores (hs : Q.Seed h S r) (N : ℕ) (c : ℝ) (w : List ι) :=
  ∑ J ∈ patterns c N, Q.score hs N J w

theorem score_nn (hs : Q.Seed h S r) (N : ℕ) (J : Finset ℕ) (w : List ι) :
    0 ≤ Q.score hs N J w := by
  unfold score Run.hit
  split_ifs <;> norm_num

theorem sparse_patterns :
    ∃ c : ℝ, 0 < c ∧ c < 1/2 ∧ ∀ {h S r} (hs : Q.Seed h S r) (f : Schedule P)
      (b N : ℕ), 0 < N → ((chargedBlocks f b Q.m N).card:ℝ) ≤ c*N →
        f.draw.ev b (Q.m*N) (Q.sumScores hs N c) ≤ Real.exp (-(Q.q/2)*N) := by
  obtain ⟨c,hc,hc',hh⟩ := rare_patterns Q.decay
    (show 0 ≤ 3*(Q.C+Q.q) from mul_nonneg (by norm_num) (add_nonneg Q.C_nonneg Q.decay.le))
  refine ⟨c,hc,hc',?_⟩
  intro h S r hs f b N hN hf
  unfold sumScores
  rw [Trials.ev_sum]
  let F (J : Finset ℕ) := f.draw.ev b (Q.m*N) (Q.score hs N J)
  refine (hh N F 1 zero_le_one ?_).trans_eq (one_mul _)
  intro J hJ
  by_cases hv : Q.valid r N J
  · let E : Run Q := ⟨h,S,r,N,J,hs,hv.2.2⟩
    have he : Q.score hs N J = E.value N := by
      funext w
      rw [score,dite_eq_left hv,Run.value,ite_eq_right hN.ne',ite_eq_left (show N = E.N from rfl)]
    unfold F
    rw [he]
    exact (E.recurrence f b hv.1 hv.2.1).terminal_bound zero_le_one Q.decay Q.C_nonneg
      (mem_filter.mp hJ).2 hf
  · have he : Q.score hs N J = fun _ ↦ 0 := funext fun _ ↦ dite_eq_right hv
    unfold F
    rw [he,Trials.const,one_mul]
    exact (Real.exp_pos _).le

end PMix.Window.Mixed.Harness
