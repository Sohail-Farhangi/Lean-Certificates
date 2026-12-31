module

public import PCoeff.RowPool

/-! # Arrival and departure membership from a single branch -/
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


theorem starts (hm : 0 < m) (T : ℝ → ℝ) (a t : ℝ) :
    t ∈ insert a (pool T a m) ↔ ∃ j < m, T^[j] a = t := by
  rw [Finset.mem_insert,mem_pool]
  constructor
  · rintro (rfl|⟨j,_,hl,hj⟩)
    · exact ⟨0,hm,rfl⟩
    exact ⟨j,hl,hj⟩
  rintro ⟨j,hj,rfl⟩
  rcases Nat.eq_zero_or_pos j with rfl|hl
  · exact Or.inl rfl
  exact Or.inr ⟨j,hl,hj,rfl⟩

theorem ends_at (he : T^[m] a = b) (hm : 0 < m) (t : ℝ) :
    t ∈ insert b (pool T a m) ↔ ∃ j < m, T^[j+1] a = t := by
  rw [Finset.mem_insert,mem_pool]
  constructor
  · rintro (rfl|⟨j,hj,hl,he⟩)
    · exact ⟨m-1,by omega,by rwa [Nat.sub_add_cancel hm]⟩
    exact ⟨j-1,by omega,by rwa [Nat.sub_add_cancel hj]⟩
  rintro ⟨j,hj,rfl⟩
  rcases (show j+1 ≤ m from hj).eq_or_lt with h|h
  · exact Or.inl (by rwa [h])
  exact Or.inr ⟨j+1,by omega,h,rfl⟩

end RowArc
end Loom

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
