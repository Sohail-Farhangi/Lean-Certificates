module

public import Mathlib.Combinatorics.HalesJewett
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring
public import Lean.Elab.Tactic.Omega

/-!
# A uniform finite-interval version of van der Waerden's theorem

The existing Hales--Jewett theorem supplies a finite dimension before a coloring
is chosen. Summing the letters of its words gives the bounded arithmetic
progression required in Section 3.7 of Alweiss--Farhangi, arXiv:2610.16605v4.

Unlike an application of the infinite-coloring version of van der Waerden's
theorem, the bound here is uniform over all colorings.
-/

@[expose] public section

namespace NilBohr

open Finset Combinatorics
open scoped BigOperators

namespace CombinatorialLine

variable {ι : Type*} [Fintype ι] {M : ℕ}

/-- The number of variable positions of a combinatorial line. -/
def step (l : Combinatorics.Line (Fin M) ι) : ℕ :=
  (Finset.univ.filter fun i => l.idxFun i = none).card

/-- The contribution of the fixed positions to the sum of the letters. -/
def base (l : Combinatorics.Line (Fin M) ι) : ℕ :=
  ∑ i, ((l.idxFun i).map Fin.val).getD 0

/-- Nondegeneracy of the combinatorial line gives a strictly positive AP step. -/
theorem step_pos (l : Combinatorics.Line (Fin M) ι) : 0 < step l := by
  classical
  obtain ⟨i, hi⟩ := l.proper
  exact Finset.card_pos.mpr ⟨i, by simp [hi]⟩

/-- Summing the letters maps a combinatorial line to an arithmetic progression. -/
theorem sum_eq_base_add_mul (l : Combinatorics.Line (Fin M) ι) (j : Fin M) :
    (∑ i, (l j i).val) = base l + j.val * step l := by
  classical
  have hentry (i : ι) : (l j i).val =
      ((l.idxFun i).map Fin.val).getD 0 + if l.idxFun i = none then j.val else 0 := by
    cases hi : l.idxFun i with
    | none => simp [hi]
    | some a => simp [hi]
  simp_rw [hentry]
  rw [Finset.sum_add_distrib]
  congr 1
  simp [step, Finset.sum_ite, mul_comm]

/-- Every word has sum bounded by the dimension times the largest letter. -/
theorem sum_le_card_mul_pred (v : ι → Fin M) :
    (∑ i, (v i).val) ≤ Fintype.card ι * (M - 1) := by
  calc
    (∑ i, (v i).val) ≤ ∑ _i : ι, (M - 1) := by
      apply Finset.sum_le_sum
      intro i _
      have hi := (v i).isLt
      omega
    _ = Fintype.card ι * (M - 1) := by simp

end CombinatorialLine

/-- Uniform finite van der Waerden theorem. The bound `W` is chosen before the coloring;
the progression starts at a nonnegative integer and has a strictly positive difference. -/
theorem finite_vanDerWaerden (κ : Type*) [Finite κ] (M : ℕ) (hM : 0 < M) :
    ∃ W : ℕ, 0 < W ∧ ∀ c : ℕ → κ,
      ∃ b q : ℕ, 0 < q ∧ b + (M - 1) * q < W ∧
        ∀ j < M, c (b + j * q) = c b := by
  classical
  obtain ⟨ι, inst, hι⟩ :=
    Combinatorics.Line.exists_mono_in_high_dimension (Fin M) κ
  let _ : Fintype ι := inst
  refine ⟨Fintype.card ι * (M - 1) + 1, by omega, ?_⟩
  intro c
  obtain ⟨l, color, hl⟩ := hι (fun v => c (∑ i, (v i).val))
  let b := CombinatorialLine.base l
  let q := CombinatorialLine.step l
  have hq : 0 < q := CombinatorialLine.step_pos l
  have hsum (j : Fin M) : (∑ i, (l j i).val) = b + j.val * q :=
    CombinatorialLine.sum_eq_base_add_mul l j
  have hmono : ∀ j : ℕ, j < M → c (b + j * q) = color := by
    intro j hj
    rw [← hsum ⟨j, hj⟩]
    exact hl ⟨j, hj⟩
  have hbound : b + (M - 1) * q ≤ Fintype.card ι * (M - 1) := by
    let j : Fin M := ⟨M - 1, by omega⟩
    have hb := CombinatorialLine.sum_le_card_mul_pred (l j)
    rw [hsum j] at hb
    exact hb
  refine ⟨b, q, hq, by omega, ?_⟩
  intro j hj
  have hb : c b = color := by simpa using hmono 0 hM
  exact (hmono j hj).trans hb.symm

/-- The numerical-color version used for the auxiliary box coloring in the paper. -/
theorem finite_vanDerWaerden_fin (r M : ℕ) (hM : 0 < M) :
    ∃ W : ℕ, 0 < W ∧ ∀ c : ℕ → Fin r,
      ∃ b q : ℕ, 0 < q ∧ b + (M - 1) * q < W ∧
        ∀ j < M, c (b + j * q) = c b :=
  finite_vanDerWaerden (Fin r) M hM

/-- For progressions of length at least two, both the start and the step are bounded by
the same `W`. This makes the bounded-step denominator clearing in Section 3.7 explicit. -/
theorem finite_vanDerWaerden_bounded_step (r M : ℕ) (hM : 2 ≤ M) :
    ∃ W : ℕ, 0 < W ∧ ∀ c : ℕ → Fin r,
      ∃ b q : ℕ, b < W ∧ 0 < q ∧ q < W ∧ b + (M - 1) * q < W ∧
        ∀ j < M, c (b + j * q) = c b := by
  obtain ⟨W, hW, h⟩ := finite_vanDerWaerden_fin r M (by omega)
  refine ⟨W, hW, ?_⟩
  intro c
  obtain ⟨b, q, hq, hend, hmono⟩ := h c
  have hqle : q ≤ (M - 1) * q := by
    calc
      q = 1 * q := by simp
      _ ≤ (M - 1) * q := Nat.mul_le_mul_right q (by omega)
  exact ⟨b, q, by omega, hq, by omega, hend, hmono⟩

/-- A positive-start version, for the convention that the ambient integers start at one. -/
theorem finite_vanDerWaerden_positive_start (r M : ℕ) (hM : 0 < M) :
    ∃ W : ℕ, 0 < W ∧ ∀ c : ℕ → Fin r,
      ∃ b q : ℕ, 0 < b ∧ 0 < q ∧ b + (M - 1) * q < W ∧
        ∀ j < M, c (b + j * q) = c b := by
  obtain ⟨W, hW, h⟩ := finite_vanDerWaerden_fin r M hM
  refine ⟨W + 1, by omega, ?_⟩
  intro c
  obtain ⟨b, q, hq, hend, hmono⟩ := h (fun n => c (n + 1))
  refine ⟨b + 1, q, by omega, hq, by omega, ?_⟩
  intro j hj
  simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hmono j hj

end NilBohr
