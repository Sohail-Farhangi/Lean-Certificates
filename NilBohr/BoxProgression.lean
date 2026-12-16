module

public import NilBohr.FiniteVanDerWaerden
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# A uniform progression in one small box

This is the auxiliary finite-box coloring in Proposition 3.7. The finite
van der Waerden bound is chosen before the real sequence. The progression
has a positive, uniformly bounded difference, and every coordinate stays
in an interval of width `1/P` along its first `M` sampled points.
-/

@[expose] public section

noncomputable section

namespace NilBohr.BoxProgression

/-- A bounded scalar determines one of finitely many equal-width bins.
The extra endpoint bin allows the closed input interval `[-1/2,1/2]`. -/
def boxIndex (P : ℕ) (x : ℝ) (hx : |x| ≤ 1 / 2) : Fin (P + 1) :=
  ⟨Nat.floor ((P : ℝ) * (x + 1 / 2)), by
    apply Nat.lt_succ_of_le
    apply Nat.floor_le_of_le
    have hhi := (abs_le.mp hx).2
    nlinarith [Nat.cast_nonneg (α := ℝ) P]⟩

theorem boxIndex_interval (P : ℕ) (hP : 0 < P) (x : ℝ) (hx : |x| ≤ 1 / 2) :
    x ∈ Set.Icc ((boxIndex P x hx).val / (P : ℝ) - 1 / 2)
      ((boxIndex P x hx).val / (P : ℝ) - 1 / 2 + 1 / P) := by
  have hPR : (0 : ℝ) < P := by exact_mod_cast hP
  have hxlo := (abs_le.mp hx).1
  have hnonneg : 0 ≤ (P : ℝ) * (x + 1 / 2) :=
    mul_nonneg hPR.le (by linarith)
  have hlo := Nat.floor_le hnonneg
  have hhi := Nat.lt_floor_add_one ((P : ℝ) * (x + 1 / 2))
  change x ∈ Set.Icc
    ((Nat.floor ((P : ℝ) * (x + 1 / 2)) : ℝ) / P - 1 / 2)
    ((Nat.floor ((P : ℝ) * (x + 1 / 2)) : ℝ) / P - 1 / 2 + 1 / P)
  have hlo' : (Nat.floor ((P : ℝ) * (x + 1 / 2)) : ℝ) / P ≤ x + 1 / 2 := by
    apply (div_le_iff₀ hPR).mpr
    nlinarith
  have hhi' : x + 1 / 2 <
      ((Nat.floor ((P : ℝ) * (x + 1 / 2)) : ℝ) + 1) / P := by
    apply (lt_div_iff₀ hPR).mpr
    nlinarith
  rw [add_div] at hhi'
  constructor <;> linarith

/-- Uniform extraction of a bounded-step progression lying in one fine
coordinate box. The number of coordinates, `P`, and `M` determine `W`,
independently of every value of the sequence. -/
theorem finite_box_progression (ι : Type*) [Fintype ι]
    (P M : ℕ) (hP : 0 < P) (hM : 2 ≤ M) :
    ∃ W : ℕ, 0 < W ∧ ∀ R : ℕ → ι → ℝ,
      (∀ k i, |R k i| ≤ 1 / 2) →
      ∃ b q : ℕ, b < W ∧ 0 < q ∧ q < W ∧ b + (M - 1) * q < W ∧
        ∃ lo : ι → ℝ, ∀ k : ℕ, k < M → ∀ i,
          R (b + k * q) i ∈ Set.Icc (lo i) (lo i + 1 / (P : ℝ)) := by
  classical
  obtain ⟨W, hW, hmono⟩ := finite_vanDerWaerden (ι → Fin (P + 1)) M (by omega)
  refine ⟨W, hW, ?_⟩
  intro R hR
  let coloring : ℕ → ι → Fin (P + 1) := fun k i => boxIndex P (R k i) (hR k i)
  obtain ⟨b, q, hq, hend, hconstant⟩ := hmono coloring
  have hqle : q ≤ (M - 1) * q := by
    calc
      q = 1 * q := by simp
      _ ≤ (M - 1) * q := Nat.mul_le_mul_right q (by omega)
  refine ⟨b, q, by omega, hq, by omega, hend,
    (fun i => ((coloring b i).val : ℝ) / P - 1 / 2), ?_⟩
  intro k hk i
  have hindex := congrArg (fun f : ι → Fin (P + 1) => (f i).val) (hconstant k hk)
  have hb := boxIndex_interval P hP (R (b + k * q) i) (hR (b + k * q) i)
  change R (b + k * q) i ∈ Set.Icc
    (((coloring (b + k * q) i).val : ℝ) / P - 1 / 2)
    (((coloring (b + k * q) i).val : ℝ) / P - 1 / 2 + 1 / P) at hb
  simpa only [hindex] using hb

end NilBohr.BoxProgression
