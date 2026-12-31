module

public import PCoeff.CircuitInside

/-! # Using the entire head on a negative jump -/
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

open Prism.Hinge Prism.Hinge.Strand
variable {G : Set ℝ} {A : List (Fin k)}

variable {q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {y X v τ : Fin k → ℝ} {K : ℝ}


namespace Circuit
open Prism Tide Harbor Traverse Traverse.Region
variable {M N : ℕ} {S : Set ℝ}


def lane (q : Rows (Fin k)) (y : Fin k → ℝ) (i : Fin k) (d : ℝ) (m n : ℕ) :=
  let a := position q.top y i - if n ≤ m then 0 else q.jump y i
  Ico a (a+d)

theorem lane_area (hd : 0 ≤ d) (q : Rows (Fin k)) (y : Fin k → ℝ) (i : Fin k) (m n : ℕ) :
    volume.real (lane q y i d m n) = d := by
  simp [lane,Real.volume_real_Ico,max_eq_left hd]

theorem lane_in (ha : a ∈ lane q y i d m n) (hg : q.jump y i ≤ 0)
    (hw : d-q.jump y i ≤ y i) :
    a ∈ piece q.top y i ∧
    (n ≤ m → a ∈ frontPart q.top y i d) ∧
    (m < n → a + q.jump y i ∈ frontPart q.top y i d) := by
  unfold lane at ha
  by_cases hh : n ≤ m
  · rw [ite_eq_left hh,sub_zero] at ha
    have ht : a ∈ piece q.top y i := ⟨ha.1,by linarith only [ha.2,hg,hw]⟩
    exact ⟨ht,fun _ ↦ ⟨ht,ha.2⟩,fun h ↦ (h.not_ge hh).elim⟩
  rw [ite_eq_right hh] at ha
  exact ⟨⟨by linarith only [hg,ha.1],by linarith only [hw,ha.2]⟩,fun h ↦ (hh h).elim,
    fun _ ↦ ⟨⟨by linarith only [ha.1],by linarith only [hg,hw,ha.2]⟩,
    show _ < _ by linarith only [ha.2]⟩⟩

end Circuit
end RankBand
end PMix.Fixed
