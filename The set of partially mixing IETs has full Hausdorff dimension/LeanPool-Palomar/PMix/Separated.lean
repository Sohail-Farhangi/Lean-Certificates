module

public import PMix.GroupGaps
public import PMix.SparseRelations

/-! # The sequence of tuples to which the Subspace Theorem applies -/
@[expose] public section
noncomputable section
open Filter
namespace PMix.Rounding

variable {d : ℕ} {D : Matrix (Fin d) (Fin d) ℤ} {l a b : ℝ}
    {K : Type*} [Field K] {v : Fin d → K} {β : K} {Q : ℕ}

/-- The positions now include the shift of one in the correction convention.
A merged coefficient is allowed to vanish. -/
structure Separated (v : Fin d → K) (β : K) (l a b : ℝ) (Q : ℕ) where
  h : ℕ
  m : ℕ → ℕ
  u : ℕ → ℕ
  x : ℕ → ℝ
  t : ℕ → Fin h → ℕ
  c : Fin h → K
  grows : Tendsto m atTop atTop
  early : ∀ n, m n ≤ u n ∧ u n ≤ 2 * m n
  ann : ∀ n, a ≤ |x n| ∧ |x n| ≤ b
  nz : ∀ n, nearest d l (x n) (u n) ≠ 0
  last : ∀ n i, t n i ≤ Q * m n
  first : ∀ i, Tendsto (fun n ↦ t n i - u n) atTop atTop
  gaps : ∀ i j, i < j → Tendsto (fun n ↦ t n j - t n i) atTop atTop
  eqn : ∀ n, traceVal v β l (x n) (Q * m n) = traceVal v β l (x n) (u n) +
    ∑ i, β⁻¹ ^ (t n i) * c i

theorem SparseRelations.separated (s : SparseRelations D v β l a b Q) :
    Nonempty (Separated v β l a b Q) := by
  obtain ⟨B,r,hr,H⟩ := s
  choose x m u J z h using H
  have hm : Tendsto m atTop atTop := tendsto_atTop_mono (fun n ↦ (h n).2.1) tendsto_id
  have hz (n j : ℕ) (hj : j ∈ J n) : evalRow v (z n j) ∈ evalRow v '' alphabet D :=
    ⟨_, ((h n).2.2.2.2.2.2.1 j hj).2.2.1, rfl⟩
  obtain ⟨φ,hφ,k,_,t,c,ht,_,hg,hs⟩ := group_gaps β J (fun n j ↦ evalRow v (z n j))
    (B := B) (fun n ↦ (h n).2.2.2.2.2.1) ((finite_alphabet D).image _) hz
  have hlim := hm.comp hφ.tendsto_atTop
  have hj (n i) := (h (φ n)).2.2.2.2.2.2.1 _ (ht n i)
  refine ⟨⟨k,m ∘ φ,u ∘ φ,x ∘ φ,fun n i ↦ t n i + 1,c,hlim,
    fun n ↦ ⟨(h _).2.2.1,(h _).2.2.2.1⟩, fun _ ↦ (h _).1,
    fun _ ↦ (h _).2.2.2.2.1, fun n i ↦ (hj n i).1, ?_, ?_, ?_⟩⟩
  · intro i
    apply tendsto_atTop.2
    intro M
    obtain ⟨N,hN⟩ := exists_nat_gt ((M : ℝ) / r)
    filter_upwards [hlim.eventually (eventually_ge_atTop N)] with n hn
    change N ≤ m (φ n) at hn
    have hM := (div_lt_iff₀ hr).mp (hN.trans_le (Nat.cast_le.mpr hn))
    have hh : u (φ n) + M ≤ t n i := by
      exact_mod_cast (show (u (φ n) : ℝ) + M ≤ t n i by linarith [(hj n i).2.1])
    simp only [Function.comp_apply]
    omega
  · intro i j hij
    simpa using hg i j hij
  · intro n
    exact ((h (φ n)).2.2.2.2.2.2.2).trans (congrArg (_ + ·) (hs n))

end PMix.Rounding
