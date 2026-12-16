module
public import Katznelson.GatePrefix

/-! Either sign of the unit step produces the same antipode at the outer level. -/
@[expose] public section
noncomputable section
namespace Katznelson.Palette
open Spin FiniteRotation
open scoped Real Quaternion

theorem half : ch 1 (root 2) = -1 := by
  have he : ch 1 (root 2) ^ 2 = (1:ℂ)^2 := by
    rw [← ch_nat,ch,show ((2:ℕ):ℤ) = (2:ℕ) by rfl,natCast_zsmul,root_order (by decide)]
    simp
  apply (eq_or_eq_neg_of_sq_eq_sq _ _ he).resolve_left
  apply ch_one_ne
  simpa using root_nonzero (q:=2) (n:=1) (by decide) (by decide)

theorem minus_turn (e : ℤ) (he : e = 1 ∨ e = -1) (v : Spin) :
    twist (modulus 0) e * v = -v := by
  have hc : ch e (root 2) = -1 := by
    rcases he with rfl | rfl
    · exact half
    simp [ch_neg,half]
  apply Subtype.ext
  change ((ch e (root 2) : ℂ) : ℍ) * v.val = -v.val
  rw [hc]
  have h1 : ((-1:ℂ) : ℍ) = -1 := by ext <;> simp
  rw [h1,neg_one_mul]

theorem active {ε δ : ℕ → ℝ} (hn : ∀ i, 0 ≤ ε i)
    (hb : ∀ i, Budget i (ε i) (δ i))
    (g g' : ℕ → Gate) (h : ℕ → Spin) (e : ℤ) (he : e = 1 ∨ e = -1) (n : ℕ)
    (hp : ∀ i < n, ¬Lit g i → Close (δ i) (g' i) (rotated i e (g i)))
    (hv : Lit g n) (v v' : Spin) :
    dist (walk n g' h v') (-walk n g h v) ≤ ∑ i ∈ Finset.range n, ε i := by
  rw [← minus_turn e he]
  exact prefix_bound hn hb g g' h e n hp v v' (Or.inl hv)

theorem stable {ε δ : ℕ → ℝ} (hn : ∀ i, 0 ≤ ε i)
    (hb : ∀ i, Budget i (ε i) (δ i))
    (g g' : ℕ → Gate) (h : ℕ → Spin) (n : ℕ)
    (hp : ∀ i < n, Close (δ i) (g' i) (g i)) (v : Spin) :
    dist (walk n g' h v) (walk n g h v) ≤ ∑ i ∈ Finset.range n, ε i := by
  have ht := prefix_bound hn hb g g' h 0 n (by simpa [rotated] using
    (show ∀ i < n, ¬Lit g i → Close (δ i) (g' i) (g i) from
      fun i hi _ => hp i hi)) v v (Or.inr (by simp))
  simpa using ht

end Katznelson.Palette
end
