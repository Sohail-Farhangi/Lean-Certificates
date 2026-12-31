module

public import PCoeff.FlagBracket

/-! # A common initial bracket on a section of positive heights -/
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


theorem initial_low (hx : x ∈ baseSet p) (hy : y ∈ baseSet p)
    (hη : 0 < η) (he : η ≤ 1) (hx' : ∀ i, η ≤ height p x i) :
    Loose p (x-η • y) 1 := by
  have hu : ∀ i, η * height p y i ≤ height p x i := by
    intro i
    exact (mul_le_of_le_one_right hη.le ((height_le hy.1 _).trans_eq hy.2)).trans (hx' i)
  have h₀ : Loose p x 0 :=
    ⟨height_nn hx.1,fun i ↦ by simpa using hx.1.1 i,fun i ↦ by simpa using hx.1.2 i⟩
  exact h₀.recentre hy.1 hη.le hu (by rwa [hy.2,mul_one,zero_add])

theorem initial_high (hx : x ∈ baseSet p) (hy : y ∈ baseSet p)
    (hη : 0 < η) (hy' : ∀ i, η ≤ height p y i) :
    Loose p (η⁻¹ • y-x) 1 := by
  constructor
  · intro i
    change 0 ≤ row p (η⁻¹ • y-x) i
    rw [map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_nonneg]
    refine ((height_le hx.1 i).trans_eq hx.2).trans ?_
    rw [le_inv_mul_iff₀ hη,mul_one]
    exact hy' _
  · intro i
    have hi := ((up_le hx.1 i).trans (height_le hx.1 i)).trans_eq hx.2
    have hl := mul_nonneg (inv_pos.mpr hη).le (hy.1.1 i)
    rw [up,position_sub,position_smul]
    unfold up at hi hl
    linarith only [hi,hl]
  intro i
  have hi := ((dn_le hx.1 i).trans (height_le hx.1 i)).trans_eq hx.2
  have hl := mul_nonneg (inv_pos.mpr hη).le (hy.1.2 i)
  rw [dn,position_sub,position_smul]
  unfold dn at hi hl
  linarith only [hi,hl]

theorem near_start (hx : x ∈ baseSet p) (hy : y ∈ baseSet p)
    (hη : 0 < η) (he : η ≤ 1) (hx' : ∀ i, η ≤ height p x i)
    (hy' : ∀ i, η ≤ height p y i) :
    Near p x y η (1+2*η⁻¹) := by
  refine ⟨1,η,η⁻¹,⟨hx.1,hy.1,by rw [hy.2]; norm_num,zero_le_one,?_,?_⟩,le_rfl,
    by linarith⟩
  · rw [hy.2,mul_one]
    exact initial_low hx hy hη he hx'
  rw [hy.2,mul_one]
  exact initial_high hx hy hη hy'

end Suspend

end PMix.Fixed
