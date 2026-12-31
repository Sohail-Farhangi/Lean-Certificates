module

public import PCoeff.IslandLast

/-! # The total cost of prescribed symbols on every prefix -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Islands
open Finset PMix.Window PMix.Fixed.Beds
open scoped Classical
variable {Q P : ℕ → ℕ} {K b n m i j s : ℕ} {β : Type} (Y : ℤ → β)


theorem palette {z : Option β} (hz : z ∈ Set.range (plan Y Q P)) :
    z ∈ insert none (some '' Set.range Y) := by
  obtain ⟨j,rfl⟩ := hz
  unfold plan
  split
  · exact Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ (Set.mem_range_self _))
  exact Set.mem_insert _ _

theorem finite_plan (h : (Set.range Y).Finite) (Q P) :
    (Set.range (plan Y Q P)).Finite :=
  ((h.image some).insert none).subset (fun _ hz ↦ palette Y hz)

theorem cost (h : (Set.range Y).Finite) (f : Option β → ℝ) (h0 : f none = 0)
    {ε : ℝ} (he : 0 < ε) :
    ∃ K : ℕ, ∀ {Q P}, Layout Q P K → ∀ n,
      ∑ j ∈ Finset.range n, f (plan Y Q P j) ≤ ε*n := by
  obtain ⟨B,hB⟩ := (h.image (fun y ↦ f (some y))).bddAbove
  obtain ⟨K,hK⟩ := exists_nat_gt (B/ε)
  refine ⟨K,fun {Q P} T n ↦ ?_⟩
  have hl (j) : f (plan Y Q P j) ≤ if ∃ i, On Q P i j then K*ε else 0 := by
    unfold plan
    by_cases hx : ∃ i, On Q P i j
    · rw [dite_eq_left hx,ite_eq_left hx]
      exact (hB (Set.mem_image_of_mem _ (Set.mem_range_self _))).trans
        ((div_lt_iff₀ he).mp hK).le
    simp [hx,h0]
  refine (sum_le_sum (fun j _ ↦ hl j)).trans ?_
  rw [← Finset.sum_filter,sum_const,nsmul_eq_mul]
  have hh : (K:ℝ)*(occupied Q P 0 n).card ≤ n := by exact_mod_cast budget T n
  simp only [occupied,imposed,zero_add] at hh
  rw [← mul_assoc,mul_comm _ (K:ℝ)]
  exact (mul_le_mul_of_nonneg_right hh he.le).trans_eq (mul_comm _ _)

end Islands

end PMix.Fixed
