module

public import PCoeff.BedPeriods

/-! # Doubling schedules whose first run of every size survives -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open PMix.Schedule Finset Real
open scoped Classical
namespace Beds
variable {L D : ℕ → ℕ} {C : ℕ} {δ : ℝ} {R : Set (ℕ × ℕ)} {q p : ℕ × ℕ} {i j m n : ℕ}


structure Layout (L : ℕ → ℕ) (δ : ℝ) (C : ℕ) (D : ℕ → ℕ) (R : Set (ℕ × ℕ)) : Prop where
  positive : ∀ i, 0 < L i
  growth : ∀ i j, i < j → 2*L i ≤ L j
  size : ∀ i, (C+1)*L i ≤ D i / 2
  served : ∀ i : ℕ, (i,0) ∈ R
  reject : ∀ p, p ∉ R → ∃ q ∈ R, p.1 < q.1 ∧ ¬ Separated L D C p q
  separated : R.Pairwise (Separated L D C)
  recurrence : ∀ m : ℕ, ∃ B : ℕ, ∀ t : ℕ, ∃ b, t ≤ b ∧ b + m ≤ t + B ∧
    ∀ u, b ≤ u → u < b + m → forced L D R u
  initial : ∀ n : ℕ, ((sites L D R 0 n).card : ℝ) ≤ δ * n
  window : ∀ s n : ℕ, sites L D R s n = ∅ ∨ ∃ q ∈ hits L D R s n,
    (∀ p ∈ hits L D R s n, L p.1 ≤ L q.1) ∧
    ((sites L D R s n \ run L D q).card : ℝ) ≤ δ * n


theorem high (hL : ∀ i, 0 < L i) (hg : ∀ i j, i < j → 2*L i ≤ L j) (m : ℕ) :
    m < L m := by
  induction m with
  | zero => exact hL 0
  | succ m ih => have := hg m (m+1) (Nat.lt_succ_self m); omega

theorem arrange (hL : ∀ i, 0 < L i) (hg : ∀ i j, i < j → 2*L i ≤ L j) (hδ : 0 < δ) :
    ∃ C D R, Layout L δ C D R := by
  obtain ⟨C,D,_,hD,hfirst,hC,hdens⟩ := periods hg hδ
  obtain ⟨R,hsep,hrej,hsynd⟩ := exists_schedule L D C hL hg hD
  refine ⟨C,D,R,hL,hg,hD,?_,hrej,hsep,?_,prefix_count hL hg hD hδ.le hdens R,
    window_sparse hL hg hD hδ.le hC hdens hsep⟩
  · intro i
    by_contra hn
    obtain ⟨q,_,hq,h⟩ := hrej (i,0) hn
    apply h
    left
    have hl : L i ≤ L q.1 := by have := hg i _ hq; omega
    simp only [start,zero_mul,add_zero,min_eq_left hl]
    have := hfirst i _ hq
    rw [Nat.succ_mul] at this
    omega
  intro m
  refine ⟨D m + 2*(C+3)*L m,fun t ↦ ?_⟩
  obtain ⟨b,hb,he,hf⟩ := hsynd m t
  have := high hL hg m
  exact ⟨b,hb,by omega,fun u hu hu' ↦ hf u hu (by omega)⟩

end Beds

end PMix.Fixed
