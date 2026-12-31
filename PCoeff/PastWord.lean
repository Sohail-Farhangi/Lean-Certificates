module

public import PCoeff.PastAt

/-! # Unique incoming coordinates and their cocycle identity -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Return
open PMix.Rauzy Pressure Matrix Finset Real
open scoped Matrix
variable {k N n m : ℕ} {r p : Rows (Fin k)} {A J l v : List (Arrow (Fin k))}

variable (C : Cut r A J)

open Radial Radial.Upper PMix.SectionMap
variable {x y z : Space k}

open PMix.Tree PMix.Tree.Branches
variable {a δ c : ℝ}

variable (M : Margin r A J a)

open Suspend PMix.Marker
variable (hs : Standard r) (hc : Clean (A++J))

open Tape
variable {ξ ζ : Tape.Path (Gaps r A J)} {s t : ℤ}


theorem exp_decay (D : ℝ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun n : ℕ ↦ D * exp (-b * n)) atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos (-b)).le
    (exp_lt_one_iff.mpr (neg_lt_zero.mpr hb))
  simpa only [mul_comm (-b), exp_nat_mul, mul_zero] using h.const_mul D

include C hs in
theorem rear_unique (h : ∀ n, y ∈ reverseTile (rearWord ξ s n)) :
    y = pastAt C hs ξ s := by
  have he := exp_decay (extent A)
    (neg_pos.mpr (log_neg C.ratio_mem.1 C.ratio_mem.2))
  exact sub_eq_zero.mp (norm_le_zero_iff.mp
    (ge_of_tendsto he (Eventually.of_forall fun n ↦ reverse_diam C hs _ _ (h n)
      _ (past_tile C hs ξ s n))))

theorem past_word (ξ : Tape.Path (Gaps r A J)) (s : ℤ) (n : ℕ) :
    Suspend.act r (spell (part ξ s n)) (pastAt C hs ξ s) = pastAt C hs ξ (s+n) := by
  apply rear_unique C hs
  intro m
  have h₁ := past_tile C hs ξ s m
  rw [reverse_image C hs] at h₁
  obtain ⟨z,hz,he⟩ := h₁
  have hh := (reverse_range C hs (rearWord ξ (s+n) (m+n)) hz).2
  have hp : rearWord ξ (s+n) n = part ξ s n := by simp [rearWord]
  rw [rear_add ξ _ m n,add_sub_cancel_right,hp,reverse_add C hs _ _ hz,he] at hh
  have hs' : reverseTile (rearWord ξ (s+n) (m+n)) ⊆ reverseTile (rearWord ξ (s+n) m) := by
    rw [Nat.add_comm m n,rear_add]
    exact rear_drop C hs _ _
  rw [rear_add ξ _ m n,add_sub_cancel_right,hp] at hs'
  exact hs' hh

end Return

end PMix.Fixed
