module

public import PCoeff.Cloud
public import PCoeff.Scales

/-! # Uniform finite sampling of radial parameters -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}


variable {m : ℕ}

def uniform (hm : 0 < m) : Law (Fin m) where
  w _ := (m:ℝ)⁻¹
  nn _ := by positivity
  one := by simp [hm.ne']

def time (i : Fin m) := 1 + (i.val:ℝ)/m

theorem time_mem (i : Fin m) : time i ∈ Icc (1:ℝ) 2 := by
  have h : (i.val:ℝ) < m := by exact_mod_cast i.isLt
  have h₀ := (div_lt_one (by exact_mod_cast (Nat.zero_lt_of_lt i.isLt) : (0:ℝ) < m)).mpr h
  unfold time
  exact ⟨le_add_of_nonneg_right (by positivity),by linarith⟩

theorem uniform_prob (hm : 0 < m) (E : Set (Fin m)) [DecidablePred (· ∈ E)] :
    (uniform hm).prob E =
    ((Finset.univ.filter (· ∈ E)).card : ℝ) / m := by
  unfold Law.prob Law.avg
  simp only [uniform]
  rw [← Finset.mul_sum]
  simp [Set.indicator,div_eq_mul_inv,mul_comm]

theorem grid_count (hm : 0 < m) (x τ : ℝ) (hτ : 0 ≤ τ) (S : Finset (Fin m))
    (h : ∀ i ∈ S, |time i - x| ≤ τ) : (S.card:ℝ) ≤ 2*τ*m+1 := by
  by_cases hS : S.Nonempty
  · let j := S.min' hS
    have hj := h j (S.min'_mem hS)
    have hi : S.card ≤ (Finset.range (⌊2*τ*m⌋₊+1)).card := by
      apply Finset.card_le_card_of_injOn (fun i : Fin m ↦ i.val-j.val)
      · intro i h'
        have hji : j.val ≤ i.val := S.min'_le i h'
        have he := abs_le.mp (h i h')
        have he' := abs_le.mp hj
        have hg : (i.val:ℝ)/m - j.val/m ≤ 2*τ := by
          unfold time at he he'
          linarith
        rw [← sub_div] at hg
        have h₀ := (div_le_iff₀ (by positivity : (0:ℝ)<m)).mp hg
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le
          (Nat.le_floor (by rw [Nat.cast_sub hji]; exact h₀)))
      intro a ha b hb he
      have ha' : j.val ≤ a.val := S.min'_le a ha
      have hb' : j.val ≤ b.val := S.min'_le b hb
      exact Fin.ext (by dsimp at he; omega)
    rw [Finset.card_range] at hi
    refine (Nat.cast_le (α := ℝ) |>.mpr hi).trans ?_
    rw [Nat.cast_add,Nat.cast_one]
    exact add_le_add (Nat.floor_le (by positivity)) le_rfl
  rw [Finset.not_nonempty_iff_eq_empty.mp hS,Finset.card_empty,Nat.cast_zero]
  positivity

end Radial

end PMix.Fixed
