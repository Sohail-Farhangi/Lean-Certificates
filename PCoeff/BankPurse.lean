module

public import PCoeff.RegionRun
public import PCoeff.PrismTwist

/-! # Area minus a reserve for each wide column -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Traverse
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock Matrix
open scoped Matrix Classical
variable {k n m : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {i j o w : Fin k}
  {x y z f τ : Fin k → ℝ} {A B U : List (Fin k)}
  {a b c d s t u : ℝ} {G F : Set ℝ}

namespace Bank
open Prism Region
variable {D T K E R : ℝ} {h g : Fin k → ℝ}


def room (k : ℕ) (D : ℝ) := (2*(k:ℝ)+2)*D
def cap (k : ℕ) (D T : ℝ) := (2*(k:ℝ)+1)*D*T

def coin (D T K x h : ℝ) :=
  if D < x then (x-D)*h - K*(2*T-h) else 0

def purse (D T : ℝ) (x h : Fin k → ℝ) :=
  ∑ i, coin D T (room k D) (x i) (h i)

def Safe (D T : ℝ) (x h : Fin k → ℝ) :=
  (∀ i, 0 < h i) ∧ ∀ i, D < x i → h i ≤ T

theorem moved (he : e.winner ≠ e.loser) (hx : WidthStep e x y)
    (hg : g = h ᵥ* e.matrix ℝ) (D T : ℝ) :
    purse D T y g - purse D T x h =
    (coin D T (room k D) (x e.winner - x e.loser) (h e.winner) -
      coin D T (room k D) (x e.winner) (h e.winner)) +
    (coin D T (room k D) (x e.loser) (h e.loser + h e.winner) -
      coin D T (room k D) (x e.loser) (h e.loser)) := by
  rw [purse,purse,← Finset.sum_sub_distrib,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ e.winner)]
  have hl : e.loser ∈ Finset.univ.erase e.winner :=
    Finset.mem_erase.mpr ⟨he.symm,Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ hl]
  have hn (i) (hi : i ∈ (Finset.univ.erase e.winner).erase e.loser) :
      coin D T (room k D) (y i) (g i) - coin D T (room k D) (x i) (h i) = 0 := by
    obtain ⟨ha,hb⟩ := Finset.mem_erase.mp hi
    rw [hx.2.2.2 i (Finset.mem_erase.mp hb).1,hg,Pairs.apply_row,Pairs.move,ite_eq_right ha,sub_self]
  rw [Finset.sum_eq_zero hn,add_zero,hx.2.2.1,hx.2.2.2 _ he.symm,hg]
  simp [Pairs.apply_row,Pairs.move,he]

end Bank

end Traverse
end PMix.Fixed
