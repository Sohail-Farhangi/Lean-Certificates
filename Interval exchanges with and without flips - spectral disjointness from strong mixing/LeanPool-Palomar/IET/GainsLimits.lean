module

public import IET.GainsPairs
public import IET.GainsForward
public import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Existence of the forward coefficients

Refining a tower preserves every pair of starts already seen within an
old word. Additional pairs crossing a word boundary have nonnegative
weight. Thus each coefficient increases monotonically and is bounded by
the original width of its first letter. This proof of convergence needs
neither a coding of the limiting interval exchange nor an error estimate
for the exceptional levels.
-/

@[expose] public section
noncomputable section

namespace IET.Prefix

open AddMonoidAlgebra Filter Finset
open scoped Topology

variable {ι Δ Γ : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup Δ]
  [DecidableEq Δ] [AddCommGroup Γ]

theorem pairCount_flatMap (g : ι → Δ) (i j : ι) (v : Δ) (A : ι → List ι) (w : List ι) :
    (∑ k, w.count k * pairCount g i j v (A k)) ≤ pairCount g i j v (w.flatMap A) := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.flatMap_cons]
    apply le_trans _ (pairCount_append _ _ _ _ _ _)
    simp only [List.count_cons, beq_iff_eq, add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul]
    simpa only [sum_ite_eq, mem_univ, ite_true, add_comm] using
      Nat.add_le_add_left ih (pairCount g i j v (A a))

theorem count_flatMap (i : ι) (A : ι → List ι) (w : List ι) :
    (∑ k, w.count k * (A k).count i) = (w.flatMap A).count i := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.flatMap_cons, List.count_append, List.count_cons, beq_iff_eq,
      add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul, ih]
    simp [add_comm]

/-- The new bottoms partition each old base when counted with multiplicities. -/
def Widths (f : ℕ → ι → List ι) (p : ℕ → ι → ℝ) : Prop :=
  (∀ n k, 0 ≤ p n k) ∧ ∀ n k, p n k = ∑ l, p (n+1) l * (f n l).count k

variable {f : ℕ → ι → List ι} {p : ℕ → ι → ℝ}

theorem Widths.refine (hp : Widths f p) (n : ℕ) (c : ι → ℕ) :
    (∑ k, p n k * (c k : ℝ)) =
      ∑ l, p (n+1) l * ((∑ k, (f n l).count k * c k : ℕ) : ℝ) := by
  simp only [hp.2 n, sum_mul, Nat.cast_sum, Nat.cast_mul, mul_sum, mul_assoc]
  rw [sum_comm]

theorem Widths.all_levels (hp : Widths f p) (i : ι) (n : ℕ) :
    (∑ k, p n k * (towerWords f n k).count i) = p 0 i := by
  induction n with
  | zero => simp [towerWords, List.count_cons]
  | succ n ih =>
    rw [← ih, hp.refine n (fun k => (towerWords f n k).count i)]
    simp only [towerWords, count_flatMap]

/-- Weighted number of pairs lying within a tower at level n. -/
def weightedPairs (g : ι → Δ) (f : ℕ → ι → List ι) (p : ℕ → ι → ℝ)
    (i j : ι) (v : Δ) (n : ℕ) : ℝ :=
  ∑ k, p n k * pairCount g i j v (towerWords f n k)

theorem Widths.mono (hp : Widths f p) (g : ι → Δ) (i j : ι) (v : Δ) :
    Monotone (weightedPairs g f p i j v) := by
  apply monotone_nat_of_le_succ
  intro n
  unfold weightedPairs
  rw [hp.refine n (fun k => pairCount g i j v (towerWords f n k))]
  refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (hp.1 (n+1) k)
  exact Nat.cast_le.mpr (pairCount_flatMap g i j v (towerWords f n) (f n k))

theorem Widths.bound (hp : Widths f p) (g : ι → Δ) (π : Δ →+ Γ) (r : Γ →+ ℝ)
    (hg : ∀ a, 0 < r (π (g a))) (i j : ι) (v : Δ) (n : ℕ) :
    weightedPairs g f p i j v n ≤ p 0 i := by
  rw [← hp.all_levels i n]
  exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (pairCount_le g π r hg i j v (towerWords f n k))) (hp.1 n k)

theorem forward_coeff_eq (g : ι → Δ) (i j : ι) (v : Δ) (n : ℕ) :
    (forward g (towerWords f n) (fun k => (p n k : ℂ)) i j).coeff v =
      (weightedPairs g f p i j v n : ℂ) := by
  simp only [forward, Matrix.of_apply, coeff_sum, Finsupp.finsetSum_apply, coeff_smul_apply,
    smul_eq_mul, polynomial, crossCount_coeff, weightedPairs, pairCount, Complex.ofReal_sum,
    Complex.ofReal_mul, Complex.ofReal_natCast]

/-- The limiting full-lattice array. -/
def forwardLimit (g : ι → Δ) (f : ℕ → ι → List ι) (p : ℕ → ι → ℝ) (v : Δ) :
    Matrix ι ι ℂ := Matrix.of fun i j => ((⨆ n, weightedPairs g f p i j v n) : ℝ)

theorem Widths.converges (hp : Widths f p) (g : ι → Δ) (π : Δ →+ Γ) (r : Γ →+ ℝ)
    (hg : ∀ a, 0 < r (π (g a))) (v : Δ) (i j : ι) :
    Tendsto (fun n => (forward g (towerWords f n) (fun k => (p n k : ℂ)) i j).coeff v)
      atTop (𝓝 (forwardLimit g f p v i j)) := by
  simp only [forward_coeff_eq]
  have hb : BddAbove (Set.range (weightedPairs g f p i j v)) :=
    ⟨p 0 i, by rintro _ ⟨n, rfl⟩; exact hp.bound g π r hg i j v n⟩
  exact (Complex.continuous_ofReal.tendsto _).comp (tendsto_atTop_ciSup (hp.mono g i j v) hb)

end IET.Prefix

end
