module

public import PCoeff.HarborRim
public import PCoeff.RelayMean

/-! # First-return counting with a single unmatched visit -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed



namespace RankBand
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
open scoped Matrix
variable {k n m l : ℕ} {p : Rows (Fin k)} {x z f : Fin k → ℝ} {i j : Fin k}
  {a b c d r s t u v y : ℝ} {T : ℝ → ℝ} {U V : List (Fin k)}


namespace Harbor
open Traverse Traverse.Region
variable {q r : Rows (Fin k)} {e : Arrow (Fin k)} {M : List (Arrow (Fin k))}
  {y v : Fin k → ℝ} {N : ℕ}

open Prism.Hinge.Strand
variable {A G B : Set ℝ}

open Relay
open scoped Classical
variable {F H : Set ℝ}


def sends (T : ℝ → ℝ) (F G H : Set ℝ) (n : ℕ) :=
  ∀ a ∈ G, ∀ j : ℕ, 0 < j → j < n → T^[j] a ∈ F →
    (∀ i : ℕ, 0 < i → i < j → T^[i] a ∉ F) → T^[j] a ∈ H

def owing (T : ℝ → ℝ) (F G : Set ℝ) (a : ℝ) (m : ℕ) :=
  ∃ j < m, T^[j] a ∈ G ∧ ∀ i, j < i → i < m → T^[i] a ∉ F

theorem owing.pays (h : owing T F G a m) (hs : sends T F G H n) (hm : m < n)
    (hf : T^[m] a ∈ F) : T^[m] a ∈ H := by
  obtain ⟨j,hj,hg,hq⟩ := h
  have he : T^[m-j] (T^[j] a) = T^[m] a := by
    rw [← Function.iterate_add_apply,Nat.sub_add_cancel hj.le]
  rw [← he] at hf ⊢
  refine hs _ hg (m-j) (by omega) (by omega) hf ?_
  intro i hi hi'
  rw [← Function.iterate_add_apply]
  exact hq _ (by omega) (by omega)

theorem owing.next (h : owing T F G a m) (hf : T^[m] a ∉ F) :
    owing T F G a (m+1) := by
  obtain ⟨j,hj,hg,hq⟩ := h
  refine ⟨j,by omega,hg,fun i hi hi' ↦ ?_⟩
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi') with hl|rfl
  · exact hq _ hi hl
  exact hf

theorem count_le (hg : G ⊆ F) (hs : sends T F G H n) (hm : m ≤ n) (a : ℝ) :
    Relay.count G T a m ≤ Relay.count H T a m + if owing T F G a m then 1 else 0 := by
  induction m with
  | zero =>
    simp only [Relay.count,Finset.range_zero,Finset.sum_empty,zero_add]
    split <;> norm_num
  | succ m ih =>
    have hu := ih (by omega)
    have hh : 0 ≤ H.indicator (fun _ ↦ (1:ℝ)) (T^[m] a) :=
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    rw [Relay.count,Relay.count,Finset.sum_range_succ,Finset.sum_range_succ]
    simp only [Relay.count] at hu
    by_cases hl : T^[m] a ∈ G
    · have ht : owing T F G a (m+1) := ⟨m,by omega,hl,fun i hi hi' ↦ by omega⟩
      rw [ite_eq_left ht,Set.indicator_of_mem hl]
      by_cases ho : owing T F G a m
      · rw [ite_eq_left ho] at hu
        rw [Set.indicator_of_mem (ho.pays hs hm (hg hl))]
        linarith
      rw [ite_eq_right ho] at hu
      linarith
    rw [Set.indicator_of_notMem hl,add_zero]
    by_cases ho : owing T F G a m
    · rw [ite_eq_left ho] at hu
      by_cases hf : T^[m] a ∈ F
      · rw [Set.indicator_of_mem (ho.pays hs hm hf)]
        split <;> linarith
      rw [ite_eq_left (ho.next hf)]
      linarith
    rw [ite_eq_right ho] at hu
    split <;> linarith

end Harbor
end RankBand
end PMix.Fixed
