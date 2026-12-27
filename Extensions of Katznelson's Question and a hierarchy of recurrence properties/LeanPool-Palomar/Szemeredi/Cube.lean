module
public import Szemeredi.Trace
public import Mathlib.Algebra.Order.BigOperators.Expect

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators
namespace Szemeredi.Seeds

variable {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]

private lemma mean_sq (f : X → ℝ) : (𝔼 x, f x)^2 ≤ 𝔼 x, f x ^ 2 := by
  simpa [Fintype.expect_const] using expect_mul_sq_le_sq_mul_sq univ f (fun _ => 1)

private lemma mean_pow (f : X → ℝ) (d : ℕ) :
    (𝔼 x, f x)^(2^d) ≤ 𝔼 x, f x ^ (2^d) := by
  induction d generalizing f with
  | zero => simp
  | succ d ih =>
    simp_rw [pow_succ', pow_mul]
    exact (pow_le_pow_left₀ (sq_nonneg _) (mean_sq f) _).trans (ih _)

omit [Nonempty X] in
private lemma remove_one (a : X → Y → ℝ) (b : Y → ℝ) (hb : ∀ y, |b y| ≤ 1) :
    (𝔼 y, 𝔼 x, a x y * b y)^2 ≤ 𝔼 r, 𝔼 s, 𝔼 y, a r y * a s y := by
  simp_rw [← expect_mul]
  have ht : (𝔼 y, b y ^ 2) ≤ 1 := expect_le univ_nonempty fun y _ => by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (hb y)
  refine (expect_mul_sq_le_sq_mul_sq univ (fun y => 𝔼 x, a x y) b).trans ?_
  refine (mul_le_of_le_one_right (expect_nonneg fun _ _ => sq_nonneg _) ht).trans_eq ?_
  simp_rw [sq, Fintype.expect_mul_expect]
  rw [expect_comm]
  exact expect_congr rfl fun _ _ => expect_comm ..

omit [Nonempty X] in
private lemma split_mean {d : ℕ} (f : (Fin (d+1) → X) → ℝ) :
    (𝔼 x, f x) = 𝔼 y, 𝔼 r, f (Fin.cons r y) := by
  rw [expect_comm, ← expect_product', univ_product_univ]
  exact (Fintype.expect_equiv (Fin.consEquiv (fun _ : Fin (d+1) => X)) _ _ (fun _ => rfl)).symm

def cubeMean : (d : ℕ) → ((Fin d → X) → ℝ) → ℝ
  | 0, a => 𝔼 x, a x
  | d+1, a => 𝔼 r, 𝔼 s, cubeMean d (fun y => a (Fin.cons r y) * a (Fin.cons s y))

/-- Repeated Cauchy--Schwarz for bounded real tests omitting one index each. -/
theorem cube_bound (d : ℕ) (a : (Fin d → X) → ℝ) (b : Fin d → (Fin d → X) → ℝ)
    (hb : ∀ i x, |b i x| ≤ 1)
    (ho : ∀ i x y, (∀ j, j ≠ i → x j = y j) → b i x = b i y) :
    (𝔼 x, a x * ∏ i, b i x) ^ (2^d) ≤ cubeMean d a := by
  induction d with
  | zero => simp [cubeMean]
  | succ d ih =>
    let z := Classical.arbitrary X
    let f := fun r (y : Fin d → X) =>
      a (Fin.cons r y) * ∏ i : Fin d, b i.succ (Fin.cons r y)
    let g := fun y => b 0 (Fin.cons z y)
    have eq : (𝔼 x, a x * ∏ i, b i x) = 𝔼 y, 𝔼 r, f r y * g y := by
      rw [split_mean]
      refine expect_congr rfl fun y _ => expect_congr rfl fun r _ => ?_
      rw [Fin.prod_univ_succ, ho 0 (Fin.cons r y) (Fin.cons z y) (by
        intro j hj
        cases j using Fin.cases with
        | zero => contradiction
        | succ j => simp)]
      unfold f g
      ring
    rw [eq, pow_succ', pow_mul, cubeMean]
    refine (pow_le_pow_left₀ (sq_nonneg _) (remove_one f g (fun _ => hb 0 _)) _).trans ?_
    refine (mean_pow _ d).trans (expect_le_expect fun r _ => ?_)
    refine (mean_pow _ d).trans (expect_le_expect fun s _ => ?_)
    let c := fun (i : Fin d) (y : Fin d → X) =>
      b i.succ (Fin.cons r y) * b i.succ (Fin.cons s y)
    have hc : ∀ i y, |c i y| ≤ 1 := by
      intro i y
      unfold c
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hb _ _)).trans (hb _ _)
    have hi : ∀ i x y, (∀ j, j ≠ i → x j = y j) → c i x = c i y := by
      intro i x y h
      have he : ∀ t : X, b i.succ (Fin.cons t x) = b i.succ (Fin.cons t y) := by
        intro t
        apply ho
        intro j hj
        cases j using Fin.cases with
        | zero => simp
        | succ j => simpa using h j (fun hh => hj (congrArg Fin.succ hh))
      unfold c
      rw [he, he]
    refine le_trans (le_of_eq ?_) (ih _ c hc hi)
    congr 1
    apply expect_congr rfl
    intro y _
    simp only [c, f, prod_mul_distrib]
    ring

/-- Collision estimate for any bounded array of cube moments which vanishes
on pairs of tuples with different indices in every part. -/
theorem collision_bound (d : ℕ) (M : (Fin d → X) → (Fin d → X) → ℝ)
    (hb : ∀ x y, M x y ≤ 1)
    (hz : ∀ x y, (∀ i, x i ≠ y i) → M x y = 0) :
    (𝔼 x, 𝔼 y, M x y) ≤ (d : ℝ) / Fintype.card X := by
  classical
  induction d with
  | zero =>
    have he : ∀ x y, M x y = 0 := fun x y => hz x y (fun i => Fin.elim0 i)
    simp [he]
  | succ d ih =>
    rw [split_mean, expect_comm]
    apply expect_le univ_nonempty
    intro r _
    have heq : ∀ x, (𝔼 y, M x y) = 𝔼 s, 𝔼 z, M x (Fin.cons s z) := fun x =>
      (split_mean (M x)).trans (expect_comm ..)
    simp_rw [heq]
    rw [expect_comm]
    have hs : (𝔼 s : X, ((d : ℝ) / Fintype.card X + if s = r then 1 else 0)) =
        ((d+1 : ℕ) : ℝ) / Fintype.card X := by
      rw [expect_add_distrib, Fintype.expect_const, expect_eq_sum_div_card]
      simp [add_div]
    rw [← hs]
    apply expect_le_expect
    intro s _
    by_cases h : s = r
    · rw [ite_eq_left h]
      refine le_trans (b := (1 : ℝ)) ?_ (le_add_of_nonneg_left (by positivity))
      exact expect_le univ_nonempty fun _ _ => expect_le univ_nonempty fun _ _ => hb _ _
    rw [ite_eq_right h, add_zero]
    apply ih (fun x y => M (Fin.cons r x) (Fin.cons s y)) (fun _ _ => hb _ _)
    intro x y he
    apply hz
    intro i
    cases i using Fin.cases with
    | zero => simpa using (Ne.symm h)
    | succ i => simpa using he i

end Szemeredi.Seeds
