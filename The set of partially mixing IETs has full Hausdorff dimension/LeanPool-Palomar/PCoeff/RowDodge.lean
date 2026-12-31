module

public import PCoeff.RowShift

/-! # Avoiding finitely many specified points by a right shift -/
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


namespace Relay
variable {j o h : ℕ} {g v : Fin k → ℝ} {e : ℝ}


namespace Loft
variable {α β : ℝ} {M N : ℕ}

open Prism.Hinge.Strand Matrix
variable {P W : List (Fin k)}

namespace PrismPair
variable {L J : ℝ}

open scoped Classical
variable {P Q : Span} {D E R : Finset Span}

namespace Loom
variable {A B C F G : Finset ℝ} {q q' o o' : ℝ → ℝ} {ξ η : ℝ → List ℝ}
  {X Y Z H : List ℝ}

namespace RowArc


theorem dodge (a b : ℝ) : ∀ᶠ u in 𝓝[>] (0:ℝ), a+u ≠ b := by
  rcases lt_or_ge a b with h|h
  · filter_upwards [small (sub_pos.mpr h)] with u hu
    exact ne_of_lt (by linarith only [hu])
  filter_upwards [small_pos] with u hu
  exact ne_of_gt (by linarith only [hu,h])

theorem dodge_all {ι : Type*} [Finite ι] (w : ι → ℝ) (T : ℝ → ℝ) (a : ℝ) (m : ℕ) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ i, ∀ j ≤ m, T^[j] a+u ≠ w i := by
  refine eventually_all.mpr fun i ↦ ?_
  have ht := eventually_all.mpr fun j : Fin (m+1) ↦ dodge (T^[j.val] a) (w i)
  exact ht.mono fun u hu j hj ↦ hu ⟨j,Nat.lt_succ_of_le hj⟩

end RowArc
end Loom

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
