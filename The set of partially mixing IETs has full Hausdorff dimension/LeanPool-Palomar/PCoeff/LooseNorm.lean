module

public import PCoeff.LooseFlags

/-! # Recovering a signed vector with additive slack -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Suspend
open PMix.Rauzy Matrix Finset
open scoped Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {e f : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {x y z : Fin k → ℝ} {t : ℝ} {i j : Fin k}

variable {A J : List (Arrow (Fin k))}

variable {D L U R c η : ℝ}


theorem Loose.norm (hx : Loose p x D) (hp : Standard p) (hD : 0 ≤ D) :
    ‖x‖ ≤ total p x + 2*D := by
  have hh := hx.total_nn
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs]
  have he (i : Fin k) : up p x i + dn p x i ≤ total p x := hx.height_le i
  rcases hp.recover i with ⟨j,hj⟩ | ⟨j,hj⟩
  · rw [hj x,abs_le]
    constructor <;> linarith only [hx.top i,hx.top j,hx.bot i,hx.bot j,he i,he j]
  rw [hj x,abs_le]
  constructor <;> linarith only [hx.top i,hx.top j,hx.bot i,hx.bot j,he i,he j]

theorem height_sub (p : Rows (Fin k)) (x y : Fin k → ℝ) (t : ℝ) (i : Fin k) :
    height p (x-t • y) i = height p x i - t * height p y i := by
  change row p (x-t • y) i = _
  rw [map_sub,map_smul]
  rfl

theorem Loose.recentre (hx : Loose p x D) (hy : y ∈ cone p) (ht : 0 ≤ t)
    (hn : ∀ i, t * height p y i ≤ height p x i)
    (hr : D + t * total p y ≤ R) :
    Loose p (x-t • y) R := by
  constructor
  · intro i
    rw [height_sub]
    exact sub_nonneg.mpr (hn i)
  · intro i
    have h := mul_le_mul_of_nonneg_left ((up_le hy i).trans (Suspend.height_le hy i)) ht
    rw [up,position_sub,position_smul]
    unfold up at h
    have he := hx.top i
    unfold up at he
    linarith only [he,h,hr]
  intro i
  have h := mul_le_mul_of_nonneg_left ((dn_le hy i).trans (Suspend.height_le hy i)) ht
  rw [dn,position_sub,position_smul]
  unfold dn at h
  have he := hx.bot i
  unfold dn at he
  linarith only [he,h,hr]

end Suspend

end PMix.Fixed
