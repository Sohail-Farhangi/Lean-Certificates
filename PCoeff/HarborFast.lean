module

public import PCoeff.HarborSelect
public import PCoeff.HarborHall

/-! # Early first-return targets satisfy Hall's inequalities with one spare -/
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


def Fast (p : Rows (Fin k)) (x : Fin k → ℝ) (d : ℝ) (n : ℕ) (i j : Fin k) :=
  ∃ a ∈ frontPart p.top x i d, ∃ m : ℕ, 0 < m ∧ m < n ∧
    (p.iet x)^[m] a ∈ frontPart p.top x j d ∧
    ∀ l : ℕ, 0 < l → l < m → (p.iet x)^[l] a ∉ near p x d

def targets (p : Rows (Fin k)) (x : Fin k → ℝ) (d : ℝ) (n : ℕ) (i : Fin k) :=
  Finset.univ.filter (Fast p x d n i)

theorem sends_to (p : Rows (Fin k)) (x : Fin k → ℝ) (d : ℝ) (n : ℕ) (I : Finset (Fin k)) :
    sends (p.iet x) (near p x d) (select p x d I)
      (select p x d (I.biUnion (targets p x d n))) n := by
  intro a ha m hm hm' he hv
  obtain ⟨i,hi,ha⟩ := mem_iUnion₂.mp ha
  obtain ⟨j,hj⟩ := mem_iUnion.mp he
  apply mem_iUnion₂.mpr
  exact ⟨j,Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,a,ha,m,hm,hm',hj,hv⟩⟩,hj⟩

theorem deficiency (hp : p.Valid) (hx : ∀ i, 0 < x i) (hw : ∀ i, |s| ≤ x i)
    (hr : rim p x f s ≤ |s|) (he : volumeLoss p x f s < n * |s|) (I : Finset (Fin k)) :
    I.card ≤ (I.biUnion (targets p x |s| n)).card + 1 := by
  let J := I.biUnion (targets p x |s| n)
  have ht := hall_measure (Mosaic.raw_preserves hp hx) measurableSet_Ico (finite_base x)
    (near_meas ..) (near_sub hp hx _) (select_meas ..) (select_sub ..)
    (select_meas ..) ((select_sub ..).trans (near_sub hp hx _)) (sends_to p x |s| n I)
  rw [select_mass hp hx (abs_nonneg s) hw I,select_mass hp hx (abs_nonneg s) hw J] at ht
  have hl := rim_sweep hp hx s f n
  by_contra! hbad
  have h₀ : (J.card:ℝ) + 2 ≤ I.card := by exact_mod_cast (show J.card+2 ≤ I.card by unfold J; omega)
  have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₀ (abs_nonneg s))
    (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  linarith only [h₁,ht,hl,he,mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

end Harbor
end RankBand
end PMix.Fixed
