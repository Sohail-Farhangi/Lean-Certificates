module
public import Covers.Film

/-! A binary formulation at every integer origin, with the same cylinder for both clauses. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven.Tempo
open Set

theorem words (Y : Binary) {R : Set ℕ} (h0 : 0 ∉ R) :
    Y.Avoids R ∧ ElevenHits Y ↔
    ∀ x : Y.states, ∀ n : ℤ, (∃ i : Fin 11, x.val (n+i.val) = true) ∧
      (∀ r ∈ R, x.val n = true → x.val (n+(r:ℤ)) = false) := by
  constructor
  · rintro ⟨ha,he⟩ x n
    obtain ⟨i,hi⟩ := he (Y.act n x)
    change x.val (0 + (i.val:ℤ) + n) = true at hi
    refine ⟨⟨i,by rwa [zero_add,add_comm] at hi⟩,?_⟩
    intro r hr hx
    cases hh : x.val (n + (r:ℤ)) with
    | false => rfl
    | true =>
      exfalso
      apply ha.2
      refine ⟨r,hr,Nat.pos_of_ne_zero (fun e => h0 (e ▸ hr)),Y.act n x,?_,?_⟩
      · change x.val (0+n) = true
        rwa [zero_add]
      change x.val (0+(r:ℤ)+n) = true
      rwa [zero_add,add_comm]
  intro h
  have he : ElevenHits Y := by
    intro x
    obtain ⟨i,hi⟩ := (h x 0).1
    exact ⟨i,hi⟩
  refine ⟨⟨?_,?_⟩,he⟩
  · obtain ⟨i,hi⟩ := he (Classical.arbitrary _)
    exact ⟨_,hi⟩
  rintro ⟨r,hr,_,x,hx,hy⟩
  change x.val (0+(r:ℤ)) = true at hy
  rw [(h x 0).2 r hr hx] at hy
  contradiction

end Katznelson.Eleven.Tempo
end
