module
public import Katznelson.PrintedSteps

/-! The four-bit worked example uses the very same slots as the three separation proofs. -/
@[expose] public section
noncomputable section
namespace Katznelson.Examples
open Finset


open Routing
variable {S : Set Profile}

/-- The four actual retained positions in the batch for 0100. -/
theorem actual_four (P : Plan S) (ho : OrderedSlots P) (h : spot 2 ∈ S) :
    ∃ j : Fin (countAt S 4), let n := slot S 3 j
      (∀ i, active S n i ↔ i < 4) ∧
      [0,1,2,3].map (P.p n) = [false,true,false,false] ∧
      [0,1,2,3].map (fun i => P.answer (start n+i)) = [false,true,false,false] ∧
      (∀ i < 4, P.atRank (start n+i) = spot 2) ∧
      ∀ k, start n ≤ k → k < start n + 1 → ¬ enabled P n 1 k := by
  let w : words S 4 := ⟨prefixWord 4 (spot 2),⟨_,h,rfl⟩⟩
  obtain ⟨j,hj⟩ := (enumerate S 4).surjective w
  let n := slot S 3 j
  have hn : 4 < n := (fits_slot ⟨_,h⟩ 3 j).1
  have hs : P.p n = spot 2 := by
    unfold n
    rw [ho,hj]
    exact trunc_eq (by decide)
  refine ⟨j,proper_size (m := 3) (j := j) ⟨_,h⟩,?_,?_,?_,?_⟩
  · change [0,1,2,3].map (P.p n) = _
    rw [hs]; rfl
  · change [0,1,2,3].map (fun i => P.answer (start n+i)) = _
    obtain ⟨a,b,c,d,_⟩ := first_eight
    simp only [List.map_cons,List.map_nil,P.bit (show 0 ≤ n by omega),
      P.bit (show 1 ≤ n by omega),P.bit (show 2 ≤ n by omega),
      P.bit (show 3 ≤ n by omega),hs,a,b,c,d]
    rfl
  · exact fun i hi => (P.same (by omega : i ≤ n)).trans hs
  exact fun _ h₁ _ h₂ => (not_lt.mpr h₁) h₂.1

end Katznelson.Examples
end
