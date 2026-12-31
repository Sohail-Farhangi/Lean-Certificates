module

public import PMix.Threshold

/-! # The potential of a finite endpoint connection -/
@[expose] public section
noncomputable section
open Set Finset
namespace PMix.Rauzy

variable {d : ℕ} {p : Rows (Fin d)} {x : Fin d → ℝ} {b t u : ℝ} {i : Fin d}

def stairs (T : ℝ → ℝ) (b : ℝ) (n : ℕ) (t : ℝ) :=
    ∑ j ∈ range (n+1), threshold (T^[j] b) t

theorem stairs_diff (T : ℝ → ℝ) (b : ℝ) (n : ℕ) (t : ℝ) :
    stairs T b n (T t) - stairs T b n t =
    (∑ j ∈ range n, (threshold (T (T^[j] b)) (T t) - threshold (T^[j] b) t)) +
        threshold b (T t) - threshold (T^[n] b) t := by
  unfold stairs
  rw [sum_range_succ',sum_range_succ,sum_sub_distrib]
  simp only [Function.iterate_succ_apply',Function.iterate_zero_apply]
  ring

def Letterwise (p : Rows (Fin d)) (x : Fin d → ℝ) (F : ℝ → ℝ) :=
    ∀ i, ∀ t ∈ piece p.top x i, ∀ u ∈ piece p.top x i,
      F (p.iet x t) - F t = F (p.iet x u) - F u


theorem Rows.Valid.stairs_letterwise (hp : p.Valid) (hx : ∀ j, 0 < x j)
    (hb : b ∈ base x) (h₁ : ∃ j, b = position p.bottom x j) {n : ℕ}
    (h₂ : ∃ j, (p.iet x)^[n] b = position p.top x j) :
    Letterwise p x (stairs (p.iet x) b n) := by
  intro i t ht u hu
  have he := threshold_fixed (fun j ↦ (hp.2.2 j).1) hx ht hu h₂
  have hf := threshold_fixed (fun j ↦ (hp.2.2 j).2) hx
    (hp.destination hx ht) (hp.destination hx hu) h₁
  rw [stairs_diff,stairs_diff,he,hf]
  congr 2
  exact sum_congr rfl fun j _ ↦ hp.threshold_change hx ht hu ((hp.iet_mapsTo hx).iterate j hb)

theorem stairs_jump (T : ℝ → ℝ) (n : ℕ) (hb : 0 < b) :
    stairs T b n 0 < stairs T b n b := by
  apply sum_lt_sum
  · intro j _
    unfold threshold
    split_ifs <;> linarith
  exact ⟨0,mem_range.mpr (Nat.succ_pos _),by simp [threshold,hb.not_ge]⟩

theorem stairs_flat (T : ℝ → ℝ) (b : ℝ) (n : ℕ) :
    ∃ ε > 0, ∀ u ∈ Set.Ico 0 ε, stairs T b n u = stairs T b n 0 := by
  induction n with
  | zero =>
    rcases le_or_gt b 0 with h|h
    · exact ⟨1,zero_lt_one,fun u hu ↦ by simp [stairs]; simp [threshold,h,h.trans hu.1]⟩
    exact ⟨b,h,fun u hu ↦ by simp [stairs]; simp [threshold,h.not_ge,hu.2.not_ge]⟩
  | succ n ih =>
    obtain ⟨ε,he,hf⟩ := ih
    let c := T^[n+1] b
    have step (u : ℝ) : stairs T b (n+1) u = stairs T b n u + threshold c u :=
      sum_range_succ _ _
    rcases le_or_gt c 0 with hc|hc
    · exact ⟨ε,he,fun u hu ↦ by rw [step,step,hf u hu]; simp [threshold,hc,hc.trans hu.1]⟩
    refine ⟨min ε c,lt_min he hc,?_⟩
    intro u hu
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hu.2
    rw [step,step,hf u ⟨hu.1,h₁⟩]
    simp [threshold,hc.not_ge,h₂.not_ge]

end PMix.Rauzy
