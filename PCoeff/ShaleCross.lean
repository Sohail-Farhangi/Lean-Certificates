module

public import PCoeff.FlintPivot
public import PCoeff.FlintLimit

/-! # The precise inequalities at a transition from open to closed -/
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

namespace Flint
open Prism Matrix
variable {w : Fin k} {A B : List (Fin k)} {g : Fin k → ℝ}

namespace Shale
variable {L : List (Arrow (Fin k))} {D E : ℝ} {H : Fin k → ℝ}


structure Crossing (p : Rows (Fin k)) (x H : Fin k → ℝ) (D E : ℝ) (e : Arrow (Fin k)) : Prop where
  step : ∃ q, Step p e q
  wins : x e.loser < x e.winner
  openAt : E < H e.winner * (x e.winner - D)
  rest : H e.winner * (x e.winner - x e.loser - D) ≤ E
  lose : (H e.loser + H e.winner) * (x e.loser - D) ≤ E
  after : ∀ m, m ≠ e.winner → H m * (x m - D) ≤ E
  bound : ∀ m, H m * (x m - 2*D) ≤ 2*E

theorem cross (hs : Step p e q) (hx : WidthStep e x y)
    (hz : ∀ i, 0 < H i) (hd : 0 ≤ D) (he : 0 ≤ E)
    (hi : Opened D E x H) (hc : ¬ Opened D E y (H ᵥ* e.matrix ℝ)) :
    Crossing p x H D E e := by
  have ha (m) (hm : m ≠ e.winner) : H m * (x m - D) ≤ E := by
    have ht : H m ≤ (H ᵥ* e.matrix ℝ) m := by
      rw [Pairs.apply_row,Pairs.move]
      split
      · exact le_add_of_nonneg_right (hz _).le
      exact le_rfl
    rw [← hx.2.2.2 _ hm]
    exact raised he (hz m).le ht hc
  refine ⟨⟨q,hs⟩,hx.2.1,?_,?_,?_,ha,closed (back hs hx hz hd he hc)⟩
  · obtain ⟨m,hm⟩ := hi
    by_cases ht : m = e.winner
    · rwa [← ht]
    exact ((ha _ ht).not_gt hm).elim
  · have h := closed hc e.winner
    rwa [hx.2.2.1,Pairs.apply_row,Pairs.move,ite_eq_right hs.1] at h
  have h := closed hc e.loser
  rwa [hx.2.2.2 _ hs.1.symm,Pairs.apply_row,Pairs.move,ite_eq_left rfl] at h

end Shale

end Flint
end Harbor
end RankBand
end PMix.Fixed
