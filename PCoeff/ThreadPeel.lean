module

public import PCoeff.ThreadSolid

/-! # At distinct nonempty ends one of the two contractions strictly reduces size -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

variable {v : Fin k → ℝ}

namespace Thread
variable {e : Arrow (Fin k)} {C D : Fin k → List Bool} {y : Fin k → ℝ} {σ : Side}


def amount (C : Fin k → List Bool) : ℕ := ∑ i, (C i).length

theorem amount_lift (e : Arrow (Fin k)) (C : Fin k → List Bool) :
    amount (lift e C) = amount C + (C e.loser).length := by
  have ht i : (lift e C i).length = (C i).length + if i = e.winner then
      (C e.loser).length else 0 := by
    by_cases hi : i = e.winner <;> simp [lift,hi]
  simp_rw [amount,ht,Finset.sum_add_distrib]
  simp

theorem Pair.peel (h : Pair p C) (hp : p.Valid) (he₀ : Ends p i j) (hi : i ≠ j)
    (hn : C j ≠ []) (hs : ∃ A, C i = A ++ C j) :
    ∃ q D, Reach p q ∧ Pair q D ∧ amount D < amount C := by
  obtain ⟨e,q,he,rfl,rfl⟩ := he₀.move hp hi
  obtain ⟨D,rfl⟩ := pull he hs
  rw [show lift e D e.loser = D e.loser by simp [lift,he.1.symm]] at hn
  exact ⟨q,D,(reach_self _).step he,h.back he hp,
    by rw [amount_lift]; exact Nat.lt_add_of_pos_right (List.length_pos_iff.mpr hn)⟩

theorem Pair.reduce (h : Pair p C) (hp : p.Valid) (he : Ends p i j) (hi : i ≠ j)
    (hn : C i ≠ []) (hm : C j ≠ []) :
    ∃ q D, Reach p q ∧ Pair q D ∧ amount D < amount C := by
  have hs := h.agree
  obtain ⟨s,A,B,ho⟩ := he
  rw [ho,agree_orient] at hs
  simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil] at hs
  have he : Ends p i j := ⟨s,A,B,ho⟩
  rcases List.append_eq_append_iff.mp hs with ⟨L,_,hL⟩|⟨L,_,hL⟩
  · exact h.peel hp he hi hm ⟨L,hL⟩
  exact h.peel hp he.swap hi.symm hn ⟨L,hL⟩

end Thread

end Hinge

end Prism
end PMix.Fixed
