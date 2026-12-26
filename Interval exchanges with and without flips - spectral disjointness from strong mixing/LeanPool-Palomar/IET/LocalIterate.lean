module

public import IET.LocalCompose

/-!
# Iterated inductions and the exact scale of their bottoms
-/

@[expose] public section
noncomputable section

namespace IET.Chart.Induction

open IET.Prefix

variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
  [DecidableEq ι] [DecidableEq κ]
  {L : Layout ι} {P : Layout κ} {Q : Layout τ} {C D : Base}

def Balanced (I : Induction L P C) : Prop :=
  ∀ i, C.a * ∑ j, ((I.word j).count i : ℝ) * P.w j = L.w i

theorem identity_balanced (L : Layout ι) : (identity L).Balanced := by
  intro i
  simp [identity, whole, List.count_cons]

omit [Fintype ι] in
theorem count_flat (i : ι) (f : κ → List ι) (w : List κ) :
    ((w.flatMap f).count i : ℝ) = ∑ j, (w.count j : ℝ) * ((f j).count i : ℝ) := by
  induction w with
  | nil => simp
  | cons j w ih =>
    simp only [List.flatMap_cons,List.count_append,List.count_cons,beq_iff_eq,
      Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, add_mul, Finset.sum_add_distrib,
      ite_mul, one_mul, zero_mul, ih]
    simp [add_comm]

theorem Balanced.followedBy {I : Induction L P C} {J : Induction P Q D}
    (hI : I.Balanced) (hJ : J.Balanced) : (I.followedBy J).Balanced := by
  intro i
  rw [← hI]
  change (C.a * D.a) * _ = _
  unfold Balanced at hJ
  simp_rw [followedBy_word, count_flat, ← hJ]
  rw [mul_assoc]
  congr 1
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

omit [DecidableEq κ] in
theorem Balanced.area {I : Induction L P C} (hI : I.Balanced) : I.Area :=
  I.area_of_counts hI

variable {K : ℕ → Layout ι} {B : ℕ → Base}

def baseAt (B : ℕ → Base) : ℕ → Base
  | 0 => whole
  | n+1 => (baseAt B n).sub (B n)

theorem baseAt_a (B : ℕ → Base) (n : ℕ) :
    (baseAt B n).a = ∏ j ∈ Finset.range n, (B j).a := by
  induction n with
  | zero => simp [baseAt,whole]
  | succ n ih =>
    rw [Finset.prod_range_succ, ← ih]
    rfl

theorem baseAt_inv (B : ℕ → Base) (n : ℕ) :
    (baseAt B n).a⁻¹ = ∏ j ∈ Finset.range n, (B j).a⁻¹ := by
  rw [baseAt_a, Finset.prod_inv_distrib]

variable (I : ∀ n, Induction (K n) (K (n+1)) (B n))

/-- One geometric induction across the first n arrows. -/
def iterate : (n : ℕ) → Induction (K 0) (K n) (baseAt B n)
  | 0 => identity (K 0)
  | n+1 => (iterate n).followedBy (I n)

omit [DecidableEq ι] in
theorem iterate_word (n : ℕ) : (iterate I n).word = towerWords (fun j => (I j).word) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext i
    rw [iterate, followedBy_word, ih]
    rfl

theorem iterate_balanced (h : ∀ n, (I n).Balanced) (n : ℕ) : (iterate I n).Balanced := by
  induction n with
  | zero => exact identity_balanced _
  | succ n ih => exact ih.followedBy (h n)

theorem iterate_area (h : ∀ n, (I n).Balanced) (n : ℕ) : (iterate I n).Area :=
  (iterate_balanced I h n).area

/-- Widths in the original coordinate, rather than in the moving base.
These are exactly the unnormalized refinement weights used by the
prefix-coefficient argument. -/
theorem base_widths (h : ∀ n, (I n).Balanced) :
    Widths (fun n => (I n).word) (fun n i => (baseAt B n).a * (K n).w i) := by
  constructor
  · exact fun n i => mul_nonneg (baseAt B n).pos.le ((K n).pos i).le
  intro n i
  dsimp only
  rw [← h n i, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change _ = ((baseAt B n).a * (B n).a * (K (n+1)).w j) * _
  ring

end IET.Chart.Induction

end
