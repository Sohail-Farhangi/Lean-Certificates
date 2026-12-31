module

public import PCoeff.RowPool

/-! # Strict prefix counts and the padded endpoint sets -/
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


def padded (T : ℝ → ℝ) (a : ℝ) (m : ℕ) (c b : ℝ) :=
  if c = 1 then insert b (pool T a m) else pool T a m

theorem Arc.pool_count (h : Arc T a b L m) (t : ℝ) :
    tally (pool T a m) t = coreRank T m a t := by
  obtain ⟨j,hj⟩ : ∃ j, m=j+1 := ⟨m-1,(Nat.sub_add_cancel h.positive).symm⟩
  subst m
  rw [core_succ,tally,partialSum,pool,Finset.sum_image,Nat.add_sub_cancel,rank]
  · exact Finset.sum_congr rfl fun _ _ ↦ rfl
  intro i _ j _ he
  exact Nat.succ.inj (h.inject he)

theorem Arc.padded_count (h : Arc T a b L m) (he : y ∉ Ioo 0 L)
    (hc : c=0 ∨ c=1) (t : ℝ) :
    tally (padded T a m c y) t = coreRank T m a t + c * probe t y := by
  have hy : y ∉ pool T a m := fun hv ↦ he (h.interior hv)
  rw [← h.pool_count,padded]
  rcases hc with rfl|rfl
  · simp
  rw [ite_eq_left rfl,tally,prefix_insert hy,tally,one_mul,add_comm,probe]

theorem mem_padded (ht : t ∈ Ioo 0 L) (hy : y ∉ Ioo 0 L) (T : ℝ → ℝ) (a : ℝ)
    (m : ℕ) (c : ℝ) : t ∈ padded T a m c y ↔ t ∈ pool T a m := by
  have hn : t ≠ y := fun he ↦ hy (he ▸ ht)
  unfold padded
  split <;> simp [hn]

end RowArc
end Loom

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
