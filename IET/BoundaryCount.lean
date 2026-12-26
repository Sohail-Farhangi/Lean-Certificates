module

public import IET.Boundary
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Positivity

/-!
# Counting the boundary by averaging radii
Rather than count a slab one coordinate at a time, choose a good radius among many
disjoint slabs. This also works for a non-injective height and in dimension one.
-/

@[expose] public section

noncomputable section

namespace IET.Boundary

open Finset

/-- A small boundary layer is found by averaging the number of constraints over
disjoint candidate layers in a fixed finite box. -/
theorem thin_shell {Δ : Type*} (B : Finset Δ) (f : Δ → ℝ) (H T : ℝ)
    (hH : 0 ≤ H) (n d m : ℕ) (hsize : B.card * d < m * n) :
    ∃ R : ℝ, T ≤ R ∧ R ≤ T + m * (2*H+1) ∧
      #{v ∈ B | f v ≤ R ∧ R - 2 * H ≤ f v} * d < n := by
  classical
  let R : ℕ → ℝ := fun i ↦ T + i * (2*H+1)
  let E : ℕ → Finset Δ := fun i ↦ B.filter fun v ↦ f v ≤ R i ∧ R i - 2 * H ≤ f v
  have sep {i j : ℕ} (h : i < j) : R i < R j - 2 * H := by
    have h' : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
    unfold R
    linarith [mul_le_mul_of_nonneg_right h' (show 0 ≤ 2*H+1 by linarith)]
  have disj : (↑(range m) : Set ℕ).PairwiseDisjoint E := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro v hi hj
    obtain ⟨_, hvi, hiv⟩ := mem_filter.mp hi
    obtain ⟨_, hvj, hjv⟩ := mem_filter.mp hj
    rcases hij.lt_or_gt with h|h
    · exact (sep h).not_ge (hjv.trans hvi)
    · exact (sep h).not_ge (hiv.trans hvj)
  have hsub : (range m).biUnion E ⊆ B := by
    intro v hv
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hv
    exact (mem_filter.mp hi).1
  have hex : ∃ i ∈ range m, (E i).card * d < n := by
    by_contra h
    apply hsize.not_ge
    calc
      m*n = ∑ _i ∈ range m, n := by simp
      _ ≤ ∑ i ∈ range m, (E i).card * d := by
        exact sum_le_sum fun i hi ↦ le_of_not_gt fun hl ↦ h ⟨i,hi,hl⟩
      _ = ((range m).biUnion E).card * d := by rw [card_biUnion disj, sum_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ (card_le_card hsub)
  obtain ⟨i, hi, hsmall⟩ := hex
  refine ⟨R i, le_add_of_nonneg_right (by positivity), ?_, hsmall⟩
  exact add_le_add_right (mul_le_mul_of_nonneg_right
    (show (i : ℝ) ≤ m by exact_mod_cast (mem_range.mp hi).le) (by positivity)) _

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The symmetric integer box in all lattice coordinates. -/
def box (ι : Type*) [Fintype ι] [DecidableEq ι] (n : ℕ) : Finset (ι → ℤ) :=
  Fintype.piFinset fun _ ↦ Finset.Icc (-(n : ℤ)) (n : ℤ)

theorem mem_box (x : ι → ℤ) (n : ℕ) :
    x ∈ box ι n ↔ ∀ i, |(x i : ℝ)| ≤ n := by
  simp only [box, Fintype.mem_piFinset, mem_Icc, abs_le]
  exact_mod_cast Iff.rfl

theorem card_box (ι : Type*) [Fintype ι] [DecidableEq ι] (n : ℕ) :
    (box ι n).card = (2*n+1) ^ Fintype.card ι := by
  simp only [box, Fintype.card_piFinset, Int.card_Icc, prod_const, card_univ]
  congr 1
  omega

theorem height_bound (r : (ι → ℤ) →+ ℝ) : ∃ L : ℝ, 0 ≤ L ∧
    ∀ n : ℕ, ∀ x ∈ box ι n, |r x| ≤ n * L := by
  classical
  let e : ι → ι → ℤ := fun i : ι ↦ Pi.single i (1 : ℤ)
  refine ⟨∑ i, |r (e i)|, sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
  intro n x hx
  have hex : x = ∑ i, (x i) • e i := by
    ext k
    rw [Finset.sum_apply, Fintype.sum_eq_single k]
    · simp [e]
    · intro i hi
      simp [e, Pi.single_eq_of_ne (Ne.symm hi)]
  calc
    _ = |∑ i, (x i : ℝ) * r (e i)| := by
      conv_lhs => rw [hex]
      simp only [map_sum, map_zsmul]
      simp only [zsmul_eq_mul]
    _ ≤ ∑ i, |(x i : ℝ) * r (e i)| := abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right ((mem_box x n).mp hx i) (abs_nonneg _)

theorem box_ratio (ι : Type*) [Fintype ι] [DecidableEq ι] (D d : ℕ) :
    ∃ m : ℕ, 0 < m ∧ (box ι (D*m)).card * d < m * (box ι m).card := by
  let k := Fintype.card ι
  let m := (2*D+1)^k * d + 1
  refine ⟨m, Nat.succ_pos _, ?_⟩
  rw [card_box, card_box]
  calc
    _ ≤ ((2*D+1)*(2*m+1))^k * d := by
      apply Nat.mul_le_mul_right
      apply Nat.pow_le_pow_left
      nlinarith
    _ = ((2*D+1)^k*d) * (2*m+1)^k := by rw [mul_pow, mul_right_comm]
    _ < m * (2*m+1)^k :=
      Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by positivity)

/-- The cone bound suffices for simultaneous truncation and strict dimension surplus. -/
theorem exists_shell {M : Type*} [Zero M] (r : (ι → ℤ) →+ ℝ) (K : (ι → ℤ) → M)
    (H C : ℝ) (hH : 0 ≤ H) (hC : 0 ≤ C)
    (hcone : ∀ v, K v ≠ 0 → ∀ i, |(v i : ℝ)| ≤ C * |r v|) (d : ℕ) :
    ∃ (R : ℝ) (A B : Finset (ι → ℤ)), (∀ a ∈ A, |r a| ≤ R - H) ∧
      (∀ a ∈ A, ∀ v, |r v| ≤ R → K (v - a) ≠ 0 → v ∈ B) ∧
      #{v ∈ B | R - 2 * H ≤ |r v|} * d < A.card := by
  obtain ⟨L, _, hL⟩ := height_bound r
  obtain ⟨D, hD⟩ := exists_nat_gt (C * (2*L+3*H+1) + 1)
  obtain ⟨m, hm, hsize⟩ := box_ratio ι D d
  obtain ⟨R, hlo, hhi, hc⟩ := thin_shell (box ι (D*m)) (fun v ↦ |r v|) H
    (m * (L + H)) hH (box ι m).card d m hsize
  refine ⟨R, box ι m, {v ∈ box ι (D*m) | |r v| ≤ R}, ?_, ?_, ?_⟩
  · intro a ha
    have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
    linarith [hL m a ha, mul_le_mul_of_nonneg_right hm' hH]
  · intro a ha v hv hk
    refine mem_filter.mpr ⟨(mem_box _ _).mpr ?_, hv⟩
    have hr : |r (v-a)| ≤ (2*L+3*H+1) * m := by
      rw [map_sub]
      linarith [abs_sub (r v) (r a), hL m a ha]
    intro i
    have hki := hcone (v-a) hk i
    rw [Pi.sub_apply, Int.cast_sub] at hki
    have hi := (mem_box a m).mp ha i
    rw [Nat.cast_mul]
    calc
      _ ≤ |(v i : ℝ) - a i| + |(a i : ℝ)| := by
        simpa using abs_add_le ((v i : ℝ) - a i) (a i)
      _ ≤ C * ((2*L+3*H+1) * m) + m :=
        add_le_add (hki.trans (mul_le_mul_of_nonneg_left hr hC)) hi
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right hD.le (Nat.cast_nonneg (α := ℝ) m)]
  · rw [filter_filter]
    exact hc

/-- Finite boundary lemma, in coefficient form. The forward array can be infinite, but
its values satisfy the cone estimate on the full lattice. A single pair of finitely
supported arrays, with nonzero scalar member, works for every specialization for which
the backward array is strip-supported and the full convolution is a delta. -/
theorem finite_boundary {Γ M : Type*} [AddCommGroup Γ] [DecidableEq Γ]
    [AddCommGroup M] [Module ℂ M] [Module.Finite ℂ M]
    (π : (ι → ℤ) →+ Γ) (r : Γ →+ ℝ) (K : (ι → ℤ) → M)
    (H C : ℝ) (hH : 0 ≤ H) (hC : 0 ≤ C)
    (hcone : ∀ v, K v ≠ 0 → ∀ i, |(v i : ℝ)| ≤ C * |r (π v)|) :
    ∃ (P : (ι → ℤ) → M) (q : (ι → ℤ) → ℂ),
      (Function.support P).Finite ∧ (Function.support q).Finite ∧ q ≠ 0 ∧
      ∀ (w : (ι → ℤ) → ℂ) (j : Γ → M →ₗ[ℂ] ℂ), (∀ a b, w (a+b) = w a * w b) →
        (∀ t, j t ≠ 0 → |r t| ≤ H) →
        (∀ t, pair π w j K t = if t = 0 then 1 else 0) →
        ∀ u, pair π w j P u = project π w q u := by
  obtain ⟨R, A, B, ha, hb, hc⟩ :=
    exists_shell (r.comp π) K H C hH hC hcone (Module.finrank ℂ M)
  obtain ⟨P, q, hp, hq, hne, hf⟩ := truncate π r K H R A B ha hb hc
  exact ⟨P, q, B.finite_toSet.subset hp, A.finite_toSet.subset hq, hne, hf⟩

end IET.Boundary

end
