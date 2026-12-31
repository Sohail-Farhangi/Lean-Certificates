module

public import PMix.Collective

/-! # A single envelope on each cell, simultaneously for all entries -/
@[expose] public section
noncomputable section
open PMix.Tower Finset
namespace PMix.Sampling

variable {A : Type*} [Fintype A] {G : ℕ} {B S K : ℝ} {P : ℝ → A → A → ℂ}

def gridCost (A : Type*) [Fintype A] (K B : ℝ) :=
  (Fintype.card A : ℝ) ^ 2 * ((Fintype.card A : ℝ) ^ 2 * (K^2*(4*B)))

theorem Capped.envelope (hp : Capped P S K) (hk : 0 ≤ K) (hg : 0 < G) (hS : 0 < S)
    (h₁ : 16*S ≤ G) (h₂ : (G:ℝ) ≤ B*S) :
    ∃ R : ℕ → ℝ, (∀ i, 0 ≤ R i) ∧
      (∀ i, ∀ t ∈ cell G i, ∀ J, rowSize (P t J) ≤ R i) ∧
      ∑ i ∈ range G, (R i)^2 ≤ gridCost A K B := by
  choose T ht hv hx using hp
  let u (J I : A) (i : ℕ) := K/S * amp G i (T J I) (fun _ ↦ 1)
  have hn (J I : A) (i : ℕ) : 0 ≤ u J I i :=
    mul_nonneg (div_nonneg hk hS.le) (amp_nonneg _ _ _ _)
  refine ⟨fun i ↦ ∑ J, ∑ I, u J I i,?_,?_,?_⟩
  · exact fun i ↦ sum_nonneg fun J _ ↦ sum_nonneg fun I _ ↦ hn J I i
  · intro i t h J
    apply le_trans _ (single_le_sum (f:=fun j ↦ ∑ I, u j I i)
      (fun j _ ↦ sum_nonneg fun I _ ↦ hn j I i) (mem_univ J))
    exact sum_le_sum fun I _ ↦ (hx J I t).trans
      (mul_le_mul_of_nonneg_left (le_amp _ _ h) (div_nonneg hk hS.le))
  exact collective (fun J i ↦ ∑ I, u J I i) (fun J ↦ collective (u J)
    (fun I ↦ single_grid hg hS h₁ h₂ (ht J I) (hv J I)))

end PMix.Sampling
