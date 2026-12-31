module

public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Logarithmically sparse corrections (§3)

The exceptional set may vary with the length. The constants in the
selection are independent of both the length and the exceptional set.
-/

@[expose] public section

namespace PMix

open Finset

/-- The positions in a half-open block. -/
def corrections (S : Finset ℕ) (a b : ℕ) : Finset ℕ :=
  S.filter (fun j => a < j ∧ j ≤ b)

@[simp] theorem mem_corrections {S : Finset ℕ} {a b i : ℕ} :
    i ∈ corrections S a b ↔ i ∈ S ∧ a < i ∧ i ≤ b :=
  mem_filter

private theorem cost_lower (S : Finset ℕ) (x : ℕ → ℕ) (hx : Monotone x)
    (n K : ℕ) (h : ∀ i < n, K ≤ (corrections S (x i) (x (i+1))).card) :
    n * K ≤ (corrections S (x 0) (x n)).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hd : Disjoint (corrections S (x 0) (x n)) (corrections S (x n) (x (n+1))) := by
      refine Finset.disjoint_left.mpr fun j h₁ h₂ => ?_
      exact (not_lt_of_ge (mem_corrections.mp h₁).2.2) (mem_corrections.mp h₂).2.1
    have hsub : corrections S (x 0) (x n) ∪ corrections S (x n) (x (n+1)) ⊆
        corrections S (x 0) (x (n+1)) := by
      intro j hj
      rcases mem_union.mp hj with hl | hr
      · obtain ⟨hS,ha,hb⟩ := mem_corrections.mp hl
        exact mem_corrections.mpr ⟨hS,ha,hb.trans (hx (Nat.le_succ n))⟩
      · obtain ⟨hS,ha,hb⟩ := mem_corrections.mp hr
        exact mem_corrections.mpr ⟨hS,(hx (Nat.zero_le n)).trans_lt ha,hb⟩
    rw [Nat.succ_mul]
    refine (Nat.add_le_add (ih fun i hi => h i (by omega)) (h n (by omega))).trans ?_
    rw [← card_union_of_disjoint hd]
    exact card_le_card hsub

private theorem light_block (S : Finset ℕ) (x : ℕ → ℕ) (hx : Monotone x)
    (n K : ℕ) (h : S.card < n * K) :
    ∃ i < n, (corrections S (x i) (x (i+1))).card < K := by
  by_contra! hbad
  exact h.not_ge ((cost_lower S x hx n K hbad).trans (card_filter_le _ _))

/-- A closed gap in the first part of a sparse block. The last bound
retains the integrality of the gap and can be used without real division. -/
theorem gap_in_block {Q m B : ℕ} (hQ : 2 ≤ Q) (hm : 4 * (B + 1) ≤ m)
    (S : Finset ℕ) (hS : (corrections S m (Q*m)).card ≤ B) :
    ∃ u v : ℕ, m ≤ u ∧ u ≤ v ∧ v ≤ 2*m ∧ m ≤ 2*(B+1)*(v-u) ∧
      ∀ j, u ≤ j → j ≤ v → j ∉ S := by
  let L := m / (B + 1)
  have hL : 4 ≤ L := (Nat.le_div_iff_mul_le (Nat.succ_pos B)).mpr hm
  have hlo : m ≤ 2 * (B+1) * (L-1) := by
    have ht : m % (B+1) + (B+1)*L = m := Nat.mod_add_div m (B+1)
    have ht' : m % (B + 1) < B + 1 := Nat.mod_lt m (Nat.succ_pos B)
    rw [Nat.mul_sub, Nat.mul_one, Nat.mul_assoc]
    omega
  have hhi : (B+1)*L ≤ m := Nat.mul_div_le m (B+1)
  let x (i : ℕ) := m + i*L
  have hx : Monotone x := fun _ _ h => Nat.add_le_add_left (Nat.mul_le_mul_right L h) m
  obtain ⟨i,hi,hzero⟩ := light_block (corrections S m (Q*m)) x hx (B+1) 1 (by omega)
  have hstart : m ≤ x i := Nat.le_add_right _ _
  have hstep : x (i+1) = x i + L := by simp [x, Nat.succ_mul, add_assoc]
  have hend : x (i+1) ≤ 2*m := by
    have h := hx (show i + 1 ≤ B + 1 from hi)
    exact h.trans (by unfold x; omega)
  refine ⟨x i + 1, x (i+1), by omega, by omega, hend, ?_, ?_⟩
  · rw [show x (i+1) - (x i + 1) = L - 1 by omega]
    exact hlo
  · intro j h₁ h₂ hj
    have hmem : j ∈ corrections (corrections S m (Q*m)) (x i) (x (i+1)) := by
      exact mem_corrections.mpr ⟨mem_corrections.mpr ⟨hj, by omega,
        h₂.trans (hend.trans (Nat.mul_le_mul_right m hQ))⟩, by omega, h₂⟩
    exact hzero.not_ge (Finset.card_pos.mpr ⟨j,hmem⟩)

/-- A logarithmic total bound gives a block with bounded cost near the
end of the available geometric scales.  If `u = ⌊log_Q(n)/4⌋`, the
blocks selected for averaging have exponents `2u+2,...,3u+1`; this
leaves room both for the lower constraint `m² ≥ n` and for a fixed
number `d` of unused terminal positions. -/
theorem sparse_geometric {A : ℝ} (hA : 0 ≤ A) {Q : ℕ} (hQ : 3 < Q) (d : ℕ) :
    ∃ B : ℕ, ∀ M : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ S : Finset ℕ,
      (S.card : ℝ) ≤ A * Real.log n →
      ∃ m : ℕ, M ≤ m ∧ n ≤ m*m ∧ Q*m + d ≤ n ∧ (∃ j : ℕ, m = Q^j) ∧
        (corrections S m (Q*m)).card ≤ B := by
  obtain ⟨B,hB⟩ := exists_nat_gt (8 * A * Real.log Q)
  have hQ' : 1 < Q := by omega
  have hQ₀ : 0 < Q := by omega
  have hQlog : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast hQ'.le)
  refine ⟨B, fun M => ⟨Q ^ (4 * (M + d + 3)), ?_⟩⟩
  intro n hn S hS
  have hn₀ : 0 < n := (pow_pos hQ₀ _).trans_le hn
  let u := Nat.log Q n / 4
  have hlog := Nat.le_log_of_pow_le hQ' hn
  have hu : M + d + 3 ≤ u := by unfold u; omega
  have hbase : 4 * u ≤ Nat.log Q n := by unfold u; omega
  have htop : Nat.log Q n + 1 ≤ 4*u + 4 := by unfold u; omega
  have hpow : Q ^ (4*u) ≤ n :=
    (Nat.pow_le_pow_right hQ₀ hbase).trans (Nat.pow_log_le_self Q hn₀.ne')
  have hupp : n < Q ^ (4*u+4) :=
    (Nat.lt_pow_succ_log_self hQ' n).trans_le (Nat.pow_le_pow_right hQ₀ htop)
  have hcost : S.card < u * B := by
    have h₁ : (n : ℝ) < (Q : ℝ) ^ (4*u+4) := by exact_mod_cast hupp
    have h₂ := Real.log_le_log (Nat.cast_pos.mpr hn₀) h₁.le
    rw [Real.log_pow] at h₂
    have hu' : 0 < (u : ℝ) := Nat.cast_pos.mpr (by omega)
    have h₃ : ((4*u+4 : ℕ) : ℝ) ≤ 8 * (u : ℝ) := by
      exact_mod_cast (show 4*u + 4 ≤ 8*u by omega)
    have h₄ : (S.card : ℝ) < (u : ℝ) * B := calc
      _ ≤ A * Real.log n := hS
      _ ≤ A * (↑(4*u+4 : ℕ) * Real.log Q) := mul_le_mul_of_nonneg_left h₂ hA
      _ ≤ A * (8 * (u : ℝ) * Real.log Q) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₃ hQlog) hA
      _ = (u : ℝ) * (8 * A * Real.log Q) := by ring
      _ < _ := mul_lt_mul_of_pos_left hB hu'
    exact_mod_cast h₄
  let x (i : ℕ) := Q ^ (2*u+2+i)
  have hx : Monotone x := fun i j hij => Nat.pow_le_pow_right hQ₀ (by omega)
  obtain ⟨i,hi,hfew⟩ := light_block S x hx u B hcost
  have hstep : x (i+1) = Q * x i := by
    unfold x
    rw [← add_assoc, pow_succ']
  have hlarge : u ≤ x i :=
    (Nat.lt_pow_self hQ').le.trans (Nat.pow_le_pow_right hQ₀ (by omega))
  have hm : n ≤ x i * x i := by
    unfold x
    rw [← pow_add]
    exact hupp.le.trans (Nat.pow_le_pow_right hQ₀ (by omega))
  have hend : Q*x i + d ≤ n := by
    have hd : d ≤ x (i+1) := (show d ≤ x i by omega).trans (hx (Nat.le_succ i))
    have he : Q * x (i+1) ≤ n := by
      unfold x
      rw [← pow_succ']
      exact (Nat.pow_le_pow_right hQ₀ (by omega)).trans hpow
    rw [← hstep]
    exact (Nat.add_le_add_left hd _).trans (by
      rw [← two_mul]
      exact (Nat.mul_le_mul_right _ (show 2 ≤ Q by omega)).trans he)
  rw [hstep] at hfew
  exact ⟨x i, by omega, hm, hend, ⟨_,rfl⟩, hfew.le⟩

/-- Uniform selection even when the parameter determining the corrections
changes at each length. `P n x` can encode the annulus condition on that
parameter and any ancillary restrictions. The interval `[u,v]` is closed. -/
theorem sparse_blocks {ι : Type*} {P : ℕ → ι → Prop} (S : ℕ → ι → Finset ℕ)
    {A : ℝ} (hA : 0 ≤ A) {Q : ℕ} (hQ : 3 < Q) (d : ℕ)
    (h : ∀ N : ℕ, ∃ n ≥ N, ∃ x, P n x ∧ ((S n x).card : ℝ) ≤ A * Real.log n) :
    ∃ B : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ M : ℕ, ∃ n x m u v,
      P n x ∧ ((S n x).card : ℝ) ≤ A * Real.log n ∧
      M ≤ m ∧ n ≤ m*m ∧ Q*m+d ≤ n ∧ (∃ j : ℕ, m = Q^j) ∧
      (corrections (S n x) m (Q*m)).card ≤ B ∧
      m ≤ u ∧ u ≤ v ∧ v ≤ 2*m ∧ c * m ≤ (v : ℝ) - u ∧
      ∀ j, u ≤ j → j ≤ v → j ∉ S n x := by
  obtain ⟨B, hB⟩ := sparse_geometric hA hQ d
  let D : ℕ := 2*(B+1)
  have hD : (0 : ℝ) < D := Nat.cast_pos.mpr (by unfold D; omega)
  refine ⟨B, (D : ℝ)⁻¹, inv_pos.mpr hD, ?_⟩
  intro M
  obtain ⟨N,hN⟩ := hB (max M (4*(B+1)))
  obtain ⟨n,hn,x,hx,hS⟩ := h N
  obtain ⟨m,hm,hm₂,hend,hpow,hfew⟩ := hN n hn (S n x) hS
  obtain ⟨u,v,hu,huv,hv,hl,hgap⟩ := gap_in_block (by omega : 2 ≤ Q)
    (max_le_iff.mp hm).2 (S n x) hfew
  refine ⟨n,x,m,u,v,hx,hS,(max_le_iff.mp hm).1,hm₂,hend,hpow,hfew,hu,huv,hv,?_,hgap⟩
  rw [inv_mul_le_iff₀ hD, ← Nat.cast_sub huv]
  exact_mod_cast (show m ≤ D * (v-u) from hl)

end PMix
