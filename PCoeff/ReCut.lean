module

public import PCoeff.LetterTail

/-! # A centered-window bound by the cost at short centers and a one-letter tail -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Pressure

namespace Gauge
open Real
open scoped Classical
variable {ι : Type*} (G : Gauge ι) {p q : ℝ} {m n : ℕ}

variable {l : ℕ}


variable {D c r : ℝ} {j : ℕ}
def recut (E : Set (Word ι (2*j+1))) : Set (Word ι (j+1+j)) :=
  (show 2*j+1 = j+1+j by omega) ▸ E

theorem recut_mass (E : Set (Word ι (2*j+1))) (p : ℝ) :
    G.mass E p = G.mass (recut E) p := by
  have he {m n : ℕ} (h : m = n) (F : Set (Word ι m)) :
      G.mass F p = G.mass (n:=n) (h ▸ F) p := by subst n; rfl
  exact he (by omega) E

def smallFee (E : Set (Word ι (2*j+1))) (b L : ℝ) :=
  ∀ u : Word ι 1, G.roof 1 u ≤ b → G.cost (m:=j) (l:=j) (recut E) u G.b ≤ L

def letterSize := G.mass (Set.univ : Set (Word ι 1)) G.a

theorem centred (h : ∀ i, G.mass (Set.univ : Set (Word ι i)) G.b ≤ 1)
    (hD : 0 ≤ D) (hr : 0 < r) (E : Set (Word ι (2*j+1)))
    (hE : G.smallFee E (c*j) (D*r^j)) :
    G.mass E G.b ≤ G.K^2*(D+G.letterSize)*(max r (exp ((G.a-G.b)*c)))^j := by
  rw [recut_mass]
  refine (G.letter_tail (m:=j) (l:=j) h _ (by positivity : 0 ≤ D*r^j) hE).trans ?_
  rw [mul_assoc (G.K^2),add_mul,show (G.a-G.b)*(c*j) = j*((G.a-G.b)*c) by ring,
    Real.exp_nat_mul]
  refine mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le (le_max_left _ _) _) hD)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le (le_max_right _ _) _)
      (G.mass_nn _ _))) (sq_nonneg _)

end Gauge
end Pressure
end PMix.Fixed
