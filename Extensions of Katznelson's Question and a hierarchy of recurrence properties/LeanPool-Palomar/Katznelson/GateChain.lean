module
public import Katznelson.GateLabel

/-! Products in increasing order. A single central sign flip survives all intervening right randomizers. -/
@[expose] public section
noncomputable section
namespace Katznelson.Palette
open Spin FiniteRotation
open scoped Real Quaternion

def chain : ℕ → (ℕ → Spin) → Spin
  | 0,_ => 1
  | n+1,f => chain n f * f n

theorem mul_dist (p q u v : Spin) : dist (p*q) (u*v) ≤ dist p u + dist q v := by
  refine (dist_triangle _ (u*q) _).trans ?_
  rw [spin_right,spin_left]

theorem chain_dist (n : ℕ) (f g : ℕ → Spin) (r : ℕ → ℝ)
    (h : ∀ k < n, dist (g k) (f k) ≤ r k) :
    dist (chain n g) (chain n f) ≤ ∑ k ∈ Finset.range n, r k := by
  induction n with
  | zero => simp [chain]
  | succ n ih =>
    rw [chain,chain,Finset.sum_range_succ]
    exact (mul_dist _ _ _ _).trans
      (add_le_add (ih fun i hi => h i (by omega)) (h n (by omega)))

theorem neg_left (p q : Spin) : (-p)*q = -(p*q) :=
  Subtype.ext (neg_mul p.val q.val)

theorem neg_right (p q : Spin) : p*(-q) = -(p*q) :=
  Subtype.ext (mul_neg p.val q.val)

theorem chain_minus (n j : ℕ) (hj : j < n) (f : ℕ → Spin) :
    chain n (fun i => if i = j then -f i else f i) = -chain n f := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [chain,chain]
    by_cases he : n = j
    · have hh : ∀ m ≤ n, chain m (fun i => if i = j then -f i else f i) = chain m f := by
        intro m hm
        induction m with
        | zero => rfl
        | succ m hi => rw [chain,chain,hi (by omega),ite_eq_right (show m ≠ j by omega)]
      rw [hh n le_rfl,ite_eq_left he,neg_right]
    rw [ih (by omega),ite_eq_right he,neg_left]

theorem chain_reverse (n j : ℕ) (hj : j < n) (f g : ℕ → Spin) (r : ℕ → ℝ)
    (h : ∀ k < n, dist (g k) (if k = j then -f k else f k) ≤ r k) :
    dist (chain n g) (-chain n f) ≤ ∑ k ∈ Finset.range n, r k := by
  rw [← chain_minus n j hj]
  exact chain_dist _ _ _ _ h

end Katznelson.Palette
end
