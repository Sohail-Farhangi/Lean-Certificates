module
public import Katznelson.RealWord

@[expose] public section
noncomputable section
namespace Katznelson.Tower
open FiniteRotation Spin NilBohr.Alweiss

/-- Finite uniformly hitting family and a periodic word. The divisibility
modulus may be a multiple of the prescribed slow-motion interval. -/
structure Word (T b k : ℕ) (δ ε : ℝ) where
  N : ℕ
  pos : 0 < N
  divides : T ∣ N
  S : Set ℕ
  hits : HitsAt S k ε
  legal : ∀ d ∈ S, T < d ∧ T ∣ d ∧ d < N
  z : ℤ → Spin
  per : Function.Periodic z N
  slow : ∀ x t : ℤ, |(t:ℝ)| ≤ T → dist (z (x+t)) (z x) < δ
  act : ∀ x : ℤ, ∀ d ∈ S, dist (z (x+(d:ℤ))) (rot (root b)*z x) < δ

theorem word_exists {T b : ℕ} (hT : 0 < T) (hb : 2 ≤ b) (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) : Nonempty (Word T b k δ ε) := by
  obtain ⟨W⟩ := real_word hT hb k hδ hε
  refine ⟨⟨W.N,W.pos,W.divides,W.S,W.hits,W.legal,fun t => W.z t,?_,?_,?_⟩⟩
  · intro x
    simpa only [Int.cast_add,Int.cast_natCast] using W.per (x:ℝ)
  · intro x t ht
    simpa only [Int.cast_add] using W.slow x t ht
  intro x d hd
  simpa only [Int.cast_add,Int.cast_natCast] using W.act x d hd

end Katznelson.Tower
end
