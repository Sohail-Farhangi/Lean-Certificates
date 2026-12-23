module
public import Katznelson.Anchor

@[expose] public section
noncomputable section
namespace Katznelson.Hamming
open Finset

variable {p K m : ℕ} [Fact p.Prime]

def color_chart {a : ZMod p} {c : Word m p → Fin K}
    (hc : ∀ x y, arc a (3*(K*(p-1))/p) x y → c x ≠ c y) :
    Chart (rotors m p) fits (K*(p-1)) where
  b l := anchor (tag a c l)
  rk l := (tag a c l).card
  bound := fun h e => ⟨(active_tag a c e).pos,(tagged hc h).bound⟩
  mono := fun _ _ hu => card_le_card (tag_mono _ _ hu)
  same := fun _ _ hu he => congrArg anchor
    (eq_of_subset_of_card_le (tag_mono _ _ hu) (le_of_eq he.symm))
  eqv := fun h e t => by
    rw [tag_sh]
    exact anchor_eqv (tagged hc h) (active_tag a c e) t
  rank_inv := fun _ _ t => by rw [tag_sh,move_card]

theorem collision {d : ℕ} (hK : 0 < K) (hd : 3*(K*(p-1))/p ≤ d)
    (a : ZMod p) (c : Word m p → Fin K) :
    ∃ x y, arc a d x y ∧ c x = c y := by
  by_contra! he
  exact Chart.impossible wall_filter
    (Nat.mul_pos hK (Nat.sub_pos_of_lt (Fact.out (p:=p.Prime)).one_lt))
    (color_chart (a:=a) (c:=c) fun x y h => he x y (le_trans h hd))

theorem budget_bound (hK : 0 < K) : 3*(K*(p-1))/p ≤ 3*K-1 := by
  have hp : 0 < p := NeZero.pos p
  have h : 3*(K*(p-1))/p < 3*K := by
    rw [Nat.div_lt_iff_lt_mul hp,← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  omega

/-- Appendix B (uniform exception budget). A conflicting directed edge
is necessarily a conflicting edge of the underlying undirected graph.
The proof even handles a single color. -/
theorem uniform_exception (hK : 2 ≤ K) {a : ZMod p} (ha : a ≠ 0)
    {d : ℕ} (hd : 3*(K*(p-1))/p ≤ d) (hm : d < m) :
    3*(K*(p-1))/p ≤ 3*K-1 ∧ ∀ c : Word m p → Fin K,
      ∃ x y, x ≠ y ∧ arc a d x y ∧ c x = c y := by
  refine ⟨budget_bound (by omega),fun c => ?_⟩
  obtain ⟨x,y,e,h⟩ := collision (by omega : 0 < K) hd a c
  refine ⟨x,y,?_,e,h⟩
  rintro rfl
  simp [arc,Ne.symm ha] at e
  omega

end Katznelson.Hamming
end
