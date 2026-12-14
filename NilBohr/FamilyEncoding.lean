module

public import NilBohr.SpecialGPEncoding
public import NilBohr.PrincipalIntervals

/-!
# One weighted polynomial matrix for a finite family

The construction uses disjoint contiguous diagonal blocks. Its dimension
and largest cumulative weight are at most `m * (D + 1)`. This slightly
looser bound avoids a shared-boundary convention while retaining constants
that depend only on the number of expressions and their degree bound.
-/

@[expose] public section

noncomputable section

namespace NilBohr.FamilyEncoding

open Polynomial Matrix WeightedMatrices PolynomialRounding PrincipalIntervals

variable {n m l : ℕ}

def blockSum {R : Type*} [Zero R]
    (A : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin m) (Fin m) R) :
    Matrix (Fin (n + m)) (Fin (n + m)) R :=
  fun i j => Fin.addCases
    (fun x => Fin.addCases (fun y => A x y) (fun _ => 0) j)
    (fun x => Fin.addCases (fun _ => 0) (fun y => B x y) j) i

def appendWeight (L : ℕ) (a : Fin n → ℕ) (b : Fin m → ℕ) : Fin (n + m) → ℕ :=
  Fin.addCases a (fun i => L + b i)

theorem blockSum_unitUpper {R : Type*} [Semiring R]
    (A : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin m) (Fin m) R)
    (hA : UnitUpper A) (hB : UnitUpper B) : UnitUpper (blockSum A B) := by
  constructor
  · intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · intro j
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · intro hji
        simpa [blockSum] using hA.1 i j (by exact hji)
      · intro hji
        simp [blockSum]
    · intro j
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · intro hji
        simp [blockSum]
      · intro hji
        simpa [blockSum] using hB.1 i j (by simpa using hji)
  · intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp [blockSum, hA.2 i]
    · simp [blockSum, hB.2 i]

theorem appendWeight_strictMono (L : ℕ) (a : Fin n → ℕ) (b : Fin m → ℕ)
    (ha : StrictMono a) (hb : StrictMono b) (hsep : ∀ i, a i < L) :
    StrictMono (appendWeight L a b) := by
  intro i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · intro j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · intro hij
      simpa [appendWeight] using ha (by exact hij)
    · intro hij
      simpa [appendWeight] using (hsep i).trans_le (Nat.le_add_right L (b j))
  · intro j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · intro hij
      have hj := j.isLt
      change n + i.val < j.val at hij
      omega
    · intro hij
      have hb' := hb (by simpa using hij)
      simpa [appendWeight] using Nat.add_lt_add_left hb' L

theorem blockSum_degreeBound (L : ℕ) (a : Fin n → ℕ) (b : Fin m → ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ[X]) (B : Matrix (Fin m) (Fin m) ℝ[X])
    (hA : DegreeBound a A) (hB : DegreeBound b B) :
    DegreeBound (appendWeight L a b) (blockSum A B) := by
  intro i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · intro j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa [blockSum, appendWeight] using hA i j
    · simp [blockSum]
  · intro j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp [blockSum]
    · have heq : L + b j - (L + b i) = b j - b i := by omega
      simpa [blockSum, appendWeight, heq] using hB i j

theorem inclusion_castAdd (b : ℕ) (h : b + l ≤ n) (i : Fin l) :
    inclusion (n := n + m) b (by omega) i = (inclusion b h i).castAdd m := by
  apply Fin.ext
  rfl

theorem inclusion_natAdd (b : ℕ) (h : b + l ≤ m) (i : Fin l) :
    inclusion (n := n + m) (n + b) (by omega) i = (inclusion b h i).natAdd n := by
  apply Fin.ext
  simp only [inclusion, Fin.val_natAdd]
  omega

theorem restrict_blockSum_left {R : Type*} [Zero R]
    (A : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin m) (Fin m) R)
    (b : ℕ) (h : b + l ≤ n) :
    restrict b (show b + l ≤ n + m by omega) (blockSum A B) = restrict b h A := by
  ext i j
  simp only [restrict, inclusion_castAdd b h, blockSum, Fin.addCases_left]

theorem restrict_blockSum_right {R : Type*} [Zero R]
    (A : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin m) (Fin m) R)
    (b : ℕ) (h : b + l ≤ m) :
    restrict (n + b) (show n + b + l ≤ n + m by omega) (blockSum A B) =
      restrict b h B := by
  ext i j
  simp only [restrict, inclusion_natAdd b h, blockSum, Fin.addCases_right]

theorem appendWeight_inclusion_left (L : ℕ) (a : Fin n → ℕ) (c : Fin m → ℕ)
    (b : ℕ) (h : b + l ≤ n) (i : Fin l) :
    appendWeight L a c (inclusion b (show b + l ≤ n + m by omega) i) =
      a (inclusion b h i) := by
  rw [inclusion_castAdd b h]
  simp [appendWeight]

theorem appendWeight_inclusion_right (L : ℕ) (a : Fin n → ℕ) (c : Fin m → ℕ)
    (b : ℕ) (h : b + l ≤ m) (i : Fin l) :
    appendWeight L a c (inclusion (n + b) (show n + b + l ≤ n + m by omega) i) =
      L + c (inclusion b h i) := by
  rw [inclusion_natAdd b h]
  simp [appendWeight]

@[simp] theorem inclusion_zero (h : 0 + n ≤ n) (i : Fin n) : inclusion 0 h i = i := by
  apply Fin.ext
  simp [inclusion]

@[simp] theorem restrict_zero {R : Type*} (A : Matrix (Fin n) (Fin n) R)
    (h : 0 + n ≤ n) : restrict 0 h A = A := by
  ext i j
  simp [restrict]

/-- A whole finite family is encoded in one matrix, with bounds independent
of every real coefficient. Each expression occupies a contiguous principal
block and retains exactly its original weight differences. -/
theorem family_encoding (m D : ℕ) (P : Fin m → SpecialGP)
    (hP : ∀ k, (P k).degree ≤ D) :
    ∃ N : ℕ, N ≤ m * (D + 1) ∧
      ∃ a : Fin N → ℕ, StrictMono a ∧ (∀ i, a i ≤ m * (D + 1)) ∧
        ∃ A : Matrix (Fin N) (Fin N) ℝ[X], UnitUpper A ∧ DegreeBound a A ∧
          ∀ k : Fin m, ∃ b : ℕ, ∃ h : b + ((P k).extraDepth + 2) ≤ N,
            restrict b h A = (P k).polynomialMatrix ∧
            ∀ i j : Fin ((P k).extraDepth + 2),
              a (inclusion b h j) - a (inclusion b h i) =
                (P k).cumulativeWeights j - (P k).cumulativeWeights i := by
  induction m with
  | zero =>
    refine ⟨0, by simp, Fin.elim0, ?_, ?_, 0, ?_, ?_, ?_⟩
    · intro i
      exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i
    · constructor <;> intro i <;> exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i
    · intro k
      exact Fin.elim0 k
  | succ m ih =>
    obtain ⟨N, hN, a, ha, habound, A, hA, hdA, hblocks⟩ :=
      ih (fun k => P k.succ) (fun k => hP k.succ)
    let d := (P 0).extraDepth + 2
    have hd : d ≤ D + 1 := by
      have hdepth := (P 0).depth_le_degree
      have hdegree := hP 0
      dsimp [d]
      omega
    let a' := appendWeight (D + 1) (P 0).cumulativeWeights a
    let A' := blockSum (P 0).polynomialMatrix A
    have hdim : d + N ≤ (m + 1) * (D + 1) := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have ha' : StrictMono a' :=
      appendWeight_strictMono _ _ _ (P 0).cumulativeWeights_strictMono ha
        (fun i => lt_of_le_of_lt ((P 0).cumulativeWeights_le_degree i)
          (by have := hP 0; omega))
    have hbound : ∀ i : Fin (d + N), a' i ≤ (m + 1) * (D + 1) := by
      intro i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp only [a', appendWeight, Fin.addCases_left]
        have hp := (P 0).cumulativeWeights_le_degree i
        have hpD := hP 0
        rw [Nat.add_mul, Nat.one_mul]
        omega
      · simp only [a', appendWeight, d, Fin.addCases_right]
        have hi := habound i
        rw [Nat.add_mul, Nat.one_mul]
        omega
    refine ⟨d + N, hdim, a', ha', hbound, A',
      blockSum_unitUpper _ _ (P 0).polynomialMatrix_unitUpper hA,
      blockSum_degreeBound _ _ _ _ _ (P 0).polynomialMatrix_degreeBound hdA, ?_⟩
    intro k
    refine Fin.cases ?_ (fun k => ?_) k
    · have hleft : 0 + ((P 0).extraDepth + 2) ≤ d := by dsimp [d]; omega
      refine ⟨0, by dsimp [d]; omega, ?_, ?_⟩
      · rw [show A' = blockSum (P 0).polynomialMatrix A from rfl,
          restrict_blockSum_left _ _ 0 hleft, restrict_zero]
      · intro i j
        change appendWeight (D + 1) (P 0).cumulativeWeights a (inclusion 0 _ j) -
            appendWeight (D + 1) (P 0).cumulativeWeights a (inclusion 0 _ i) = _
        rw [appendWeight_inclusion_left _ _ _ 0 hleft,
          appendWeight_inclusion_left _ _ _ 0 hleft]
        simp
    · obtain ⟨b, hb, hblock, hweight⟩ := hblocks k
      refine ⟨d + b, by omega, ?_, ?_⟩
      · rw [show A' = blockSum (P 0).polynomialMatrix A from rfl,
          restrict_blockSum_right _ _ b hb]
        exact hblock
      · intro i j
        change appendWeight (D + 1) (P 0).cumulativeWeights a (inclusion (d + b) _ j) -
            appendWeight (D + 1) (P 0).cumulativeWeights a (inclusion (d + b) _ i) = _
        rw [appendWeight_inclusion_right _ _ _ b hb,
          appendWeight_inclusion_right _ _ _ b hb]
        have hw := hweight i j
        omega

end NilBohr.FamilyEncoding
