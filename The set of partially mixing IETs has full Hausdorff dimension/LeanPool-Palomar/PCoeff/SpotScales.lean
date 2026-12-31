module

public import PCoeff.SpotExchange

/-! # Propagating a failure of detection to unbounded positive time scales -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

variable {k : ℕ} {u v : ℝ} {g : Bool} {π : Equiv.Perm (Fin k)}
namespace Peak.Channeled
open PMix.Rauzy Return Defect Suspend Fabric
open scoped Matrix
variable {C : Channeled π} {x z : Fin k → ℝ} {s t : ℝ}

namespace Spot
variable {X Y : Spot C} {H : Block C.row C.L C.R 1}


variable {S : ℤ → Spot C} {D : ℤ → Block C.row C.L C.R 1}
  (h : ∀ i, (S i).Step (S (i+1)) (D i))
  (hf : ∀ i, (S i).free)
  (hn : ∀ i, ¬ test C.row C.L C.R u (D i 0) (S (i+1)).w (S i).z)
  (hl : u < Room.fine k C.eps)

include h hf hn hl

theorem above_tick (i : ℤ) (he : (S i).admits t u) : t < Room.tick C.eps := by
  by_contra! ht
  have hp := Room.tick_pos C.small
  have hg (n : ℕ) : Room.tick C.eps * k^n ≤ t := by
    induction n generalizing i t with
    | zero => simpa using ht
    | succ n ih =>
      have hl' : Room.tick C.eps * boost (D i) (S i).z < t :=
        lt_of_not_ge fun h₀ ↦ hn i ((S i).detect _ (h i).1 (hf i) ht h₀ he hl)
      have hr := (h i).route.high
      have hh := (le_div_iff₀ hr).mp (ih _ ((h i).forward he) ((le_div_iff₀ hr).mpr hl'.le))
      rw [pow_succ,← mul_assoc]
      exact (mul_le_mul_of_nonneg_left (step_growth _ _) (by positivity)).trans hh
  obtain ⟨n,hg'⟩ := pow_unbounded_of_one_lt (t / Room.tick C.eps) C.cut.large
  exact (not_lt_of_ge (hg n)) ((div_lt_iff₀' hp).mp hg')

theorem excludes (i : ℤ) (ht : 0 < t) (he : (S i).admits t u) : False := by
  have hg (n : ℕ) : (k:ℝ)^n*t ≤ Room.tick C.eps := by
    induction n generalizing i t with
    | zero => simpa using (above_tick h hf hn hl i he).le
    | succ n ih =>
      have hs := h (i-1)
      rw [sub_add_cancel] at hs
      have hh := ih _ (mul_pos hs.route.high ht) (hs.backward he)
      rw [pow_succ,mul_assoc]
      exact (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (step_growth _ _) ht.le) (by positivity)).trans hh
  obtain ⟨n,hg'⟩ := pow_unbounded_of_one_lt (Room.tick C.eps / t) C.cut.large
  exact (not_lt_of_ge (hg n)) ((div_lt_iff₀ ht).mp hg')

end Spot

end Peak.Channeled

end PMix.Fixed
