module

public import PCoeff.OakFloor

/-! # A dynamical sufficient condition for the rank account -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed





namespace RankBand
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
open scoped Matrix
variable {k n m l : ℕ} {p : Rows (Fin k)} {x z f : Fin k → ℝ} {i j : Fin k}
  {a b c d r s t u v y : ℝ} {T : ℝ → ℝ} {U V : List (Fin k)}


namespace Relay
variable {j o h : ℕ} {g v : Fin k → ℝ} {e : ℝ}


namespace Loft
variable {α β : ℝ} {M N : ℕ}


def Payable (p : Rows (Fin k)) (x : Fin k → ℝ) (d : ℝ) (w : Fin k) : Prop :=
  ∀ {a b : ℝ} {n l m : ℕ} {f g : Fin k → ℝ} {i : Fin k},
  a ∈ base x → Run p x f n d a → Run p x g l d b → height p (g-f) = 0 →
    a-d < position p.top x i → position p.top x i ≤ a → (p.iet x)^[m+1] a = b →
    2 ≤ 2*levy (p.iet x) n l m a b d + adjustment (p.iet x) n l a b d +
      position p.top (g-f) w

theorem payable_of_gap (hp : Standard p) (hx : ∀ i, 0 < x i)
    (hi : PMix.Window.Independent x) (hz : ∀ i, 0 < height p z i) (hd : 0 < d)
    {w : Fin k} (ht : Two p w) (hg : Gap p x d w) : Payable p x d w :=
  fun ha h₁ h₂ hv hu he hm ↦
    corrected hp hx hi hz ha hd h₁ h₂ hv hu he hm ht hg

end Loft
end Relay
end RankBand
end PMix.Fixed
