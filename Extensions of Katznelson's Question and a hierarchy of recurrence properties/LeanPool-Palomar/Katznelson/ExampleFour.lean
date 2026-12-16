module
public import Katznelson.ExamplePairs
public import Katznelson.RouteMask

/-! The exact prefix 0100, the four resulting high bits, the common high profile, and exclusion of any same-batch mask in the second test. -/
@[expose] public section
noncomputable section
namespace Katznelson.Examples
open Finset

open Routing
variable {S : Set Profile}

theorem occurs (hn : S.Nonempty) (P : Plan S) (ho : InOrder P)
    (h : spot 2 ∈ S) : ∃ n ≥ 3, P.p n = spot 2 := by
  let w : words S 4 := ⟨prefixWord 4 (spot 2),⟨_,h,rfl⟩⟩
  obtain ⟨i,hi⟩ := (enumerate S 4).surjective w
  refine ⟨initial S 3 + i.val,((advance hn).id_le 3).trans (Nat.le_add_right ..),?_⟩
  rw [ho 3 i,hi]
  exact trunc_eq (by decide)

theorem four_batch (hn : S.Nonempty) (P : Plan S) (ho : InOrder P) (h : spot 2 ∈ S) :
    ∃ n ≥ 3,
      [0,1,2,3].map (P.p n) = [false,true,false,false] ∧
      [0,1,2,3].map (fun i => P.answer (start n+i)) = [false,true,false,false] ∧
      (∀ i < 4, P.atRank (start n+i) = spot 2) ∧
      ∀ j, start n ≤ j → j < start n + 1 → ¬ enabled P n 1 j := by
  obtain ⟨n,h₁,h₂⟩ := occurs hn P ho h
  refine ⟨n,h₁,?_,?_,?_,?_⟩
  · rw [h₂]; rfl
  · obtain ⟨a,b,c,d,_⟩ := first_eight
    simp only [List.map_cons,List.map_nil,P.bit (show 0 ≤ n by omega),
      P.bit (show 1 ≤ n by omega),P.bit (show 2 ≤ n by omega),P.bit h₁,h₂,a,b,c,d]
    rfl
  · exact fun i hi => (P.same (by omega : i ≤ n)).trans h₂
  exact fun _ hj _ hk => (not_lt.mpr hj) hk.1

end Katznelson.Examples
end
