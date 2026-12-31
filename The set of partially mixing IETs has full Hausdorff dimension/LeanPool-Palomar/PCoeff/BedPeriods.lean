module

public import PMix.ScheduleCounts

/-! # Periods for arbitrary doubling lengths, with space for the first run each time -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open PMix.Schedule Finset Real
open scoped Classical
namespace Beds
variable {L D : ℕ → ℕ} {C : ℕ} {δ : ℝ} {R : Set (ℕ × ℕ)} {q p : ℕ × ℕ} {i j m n : ℕ}


theorem periods (hg : ∀ i j, i < j → 2*L i ≤ L j) (hδ : 0 < δ) :
    ∃ (C : ℕ) (D : ℕ → ℕ), (∀ i, Even (D i)) ∧ (∀ i, (C+1)*L i ≤ D i / 2) ∧
      (∀ i j, i < j → D i / 2 + (C+1)*L i ≤ D j / 2) ∧
      (8 ≤ δ * (C : ℝ)) ∧
      ∀ S : Finset ℕ, (∑ i ∈ S, (L i : ℝ) / (D i : ℝ)) ≤ δ / 6 := by
  obtain ⟨C,hC⟩ := exists_nat_gt (8 / δ)
  let r (i : ℕ) := (δ / 12) * (1 / (2 : ℝ)) ^ i
  have hr (i : ℕ) : 0 < r i := by unfold r; positivity
  choose M hM using (fun i ↦ exists_nat_gt ((L i : ℝ) / r i))
  let f (i : ℕ) := M i + 2 * ((C+1)*L i) + 1
  let b (i : ℕ) := ∑ j ∈ range (i+1), f j
  have he (i : ℕ) : M i + 2 * ((C+1)*L i) + 1 ≤ b i :=
    single_le_sum (f:=f) (fun _ _ ↦ Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_self i))
  let D (i : ℕ) := b i+b i
  have hfrac (i : ℕ) : (L i : ℝ) / D i ≤ r i := by
    have hp : M i < D i := by have := he i; unfold D; omega
    have hp₀ := Nat.cast_pos (α:=ℝ) |>.mpr (Nat.zero_lt_of_lt hp)
    rw [div_le_iff₀ hp₀,mul_comm]
    exact (div_le_iff₀ (hr i)).mp ((hM i).le.trans (by exact_mod_cast hp.le))
  refine ⟨C,D,fun i ↦ ⟨b i,rfl⟩,fun i ↦ ?_,?_,?_,?_⟩
  · have := he i; unfold D; omega
  · intro i j hij
    have h₁ : b i ≤ ∑ t ∈ range j, f t :=
      sum_le_sum_of_subset (range_mono hij)
    have h₂ : (C+1)*L i ≤ (C+1)*L j := Nat.mul_le_mul_left _ (by have := hg _ _ hij; omega)
    have h₃ : b j = (∑ t ∈ range j, f t) + f j := sum_range_succ _ _
    have h₄ : (C+1)*L j ≤ f j := by unfold f; omega
    unfold D
    omega
  · rw [mul_comm]
    exact (div_le_iff₀ hδ).mp hC.le
  · intro S
    refine (Finset.sum_le_sum (s := S) fun i _ => hfrac i).trans ?_
    rw [← Finset.mul_sum]
    have hsum : (∑ i ∈ S, (1/(2 : ℝ))^i) ≤ 2 :=
      (summable_geometric_two.sum_le_tsum S (fun i _ => by positivity)).trans_eq tsum_geometric_two
    exact (mul_le_mul_of_nonneg_left hsum (show 0 ≤ δ / 12 by positivity)).trans_eq (by ring)

end Beds

end PMix.Fixed
