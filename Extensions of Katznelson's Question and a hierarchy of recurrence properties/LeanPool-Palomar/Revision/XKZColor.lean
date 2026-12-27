module
public import Revision.XKZEdges

/-! On the same large subset, the new colour changes at every new edge
and is unchanged under every smaller displacement. -/
@[expose] public section
noncomputable section
namespace Katznelson.Correspondence.Kriz
open Finset
open Filter Topology Function
open TopologicalSpace

open Hamming
variable {p : ℤ} {m d L : ℕ}

theorem color (hp : 0 < p) (hL : 0 < L)
    (hm : (4*(2*d)+1)^2 * L^2 ≤ m/2+1) (hmd : d < m) (s : Finset ℤ) :
    let B := 2*((m*L:ℕ):ℤ)
    ∃ (F : Finset ℤ) (f : ℤ → ZMod 2), F ⊆ s ∧
      (s.card-F.card)*L ≤ 2*s.card ∧ Cyclic (scale p B m) f ∧
      Switch F (edges p B m d) f ∧ ∀ x ∈ F, ∀ a : ℤ, |a| < p → f (x+a) = f x := by
  intro B
  have ht : 0 < m := by omega
  have hj : 0 < m*L := by positivity
  have hb : 0 < B := by unfold B; positivity
  obtain ⟨j,G,hg,he,hs⟩ := offsets p s m (m*L) hj
  obtain ⟨u,F,hf,hf',hu⟩ := margin G (track p B j) hm
  refine ⟨F,fun x => majority (track p B j x + u),hf.trans hg,?_,?_,?_,?_⟩
  · rw [mul_left_comm] at he
    have := Nat.le_of_mul_le_mul_left he ht
    have hc := card_le_card hg
    have ha := card_le_card hf
    rw [show s.card-F.card = (s.card-G.card)+(G.card-F.card) by omega,add_mul]
    omega
  · intro x a ha
    dsimp only
    rw [period hp hb j x a ha]
  · intro x hx a ha
    obtain ⟨v,w,hh,rfl⟩ := (entry _).mp ha
    dsimp only
    rw [advances hp hb (hs x (hf hx)) v w u]
    exact turns (arc_add hh _) (hu x hx)
  · intro x hx a ha
    dsimp only
    rw [unchanged hp hb (hs x (hf hx)) ha]

end Katznelson.Correspondence.Kriz
end
