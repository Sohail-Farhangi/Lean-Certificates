module

public import PCoeff.LoftEvaluation

/-! # Full successful-head control for reversals outside the even-order pair -/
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

open PMix.Window PMix.Fixed.Absolute.Frame Matrix
variable {w : Fin k} {A : Matrix (Fin k) (Fin k) ℝ}

namespace Reflected
variable {L R : List (Fin k)} {j : Fin k}


theorem matched (hp : Standard p) (hr : p.bottom = p.top.reverse) (hk : k % 4 ≠ 3) :
    Matched p := by
  obtain ⟨w,ht,hw⟩ := scale hp hr
  refine ⟨w,ht,pw p.top,pw_split hp.1 hr,?_⟩
  intro v _ hv hu t h₀ he
  rw [hw _ hv] at hu
  obtain ⟨m,rfl⟩ := h₀
  have hh := quadratic hp.1 hr hv hu
  have h₁ : (∑ i, v i) = 1 ∨ (∑ i, v i) = -1 := by
    rcases le_total 0 (∑ i, v i) with h|h
    · left; rwa [abs_of_nonneg h] at hu
    right
    rw [abs_of_nonpos h] at hu
    linarith only [hu]
  rcases h₁ with h|h
  · have hm : 4 * m = (k:ℤ) + 1 := by
      exact_mod_cast (show 4 * (m:ℝ) = (k:ℝ) + 1 by linarith only [hh,he,h])
    omega
  have hm : 4 * m = (k:ℤ) - 3 := by
    exact_mod_cast (show 4 * (m:ℝ) = (k:ℝ) - 3 by linarith only [hh,he,h])
  omega

theorem rim_bound (hp : Standard p) (hr : p.bottom = p.top.reverse) (hk : k % 4 ≠ 3)
    (hx : ∀ i, 0 < x i) (hi : Independent x) (hz : ∀ i, 0 < Suspend.height p z i)
    (hs : s ≠ 0) (f : Fin k → ℝ) : Budget p x f s :=
  (matched hp hr hk).budget hp hx hi hz hs f

end Reflected
end Loft
end Relay
end RankBand
end PMix.Fixed
