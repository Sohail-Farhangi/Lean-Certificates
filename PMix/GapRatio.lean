module

public import PMix.LineGap

/-! # Even a change in lattice address has bounded relative cost -/
@[expose] public section
noncomputable section
open Matrix PMix.Wedge
open scoped Matrix
namespace PMix.Window

variable {k : ℕ} {h z u v : Row k} {δ B t η θ : ℝ} {M : Square k}

theorem close.ratio (hp : close η t h z) (hq : close η t (h ᵥ* M) v)
    (hh : Direction δ h) (hm : Admissible δ M) (hs : Stretch B M)
    (hg : LatticeAction M) (hz : Grid z) (hv : Grid v)
    (hη : (k+1:ℝ)*η ≤ 1/2) :
    altitude h z ≤ 2 * k * B * altitude (h ᵥ* M) v := by
  let u := v ᵥ* M⁻¹
  have he : u ᵥ* M = v := redo_vec v hm.unit
  have hu : Grid u := (hg u).mp (by rwa [he])
  rcases eq_or_ne u z with heq|hne
  · rw [heq] at he
    let a := total v / total (h ᵥ* M)
    apply (hh.at_most a z).trans
    calc
      _ ≤ 2 * (B * ‖(z - a • h) ᵥ* M‖) :=
        mul_le_mul_of_nonneg_left (hs.lower _) (by norm_num)
      _ ≤ 2 * (B * (k * altitude (h ᵥ* M) v)) := by
        rw [sub_vecMul,smul_vecMul,he]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left ((hh.image hm).center_bound v) hs.pos.le) (by norm_num)
      _ = _ := by ring
  · have hq' : close η t (h ᵥ* M) (u ᵥ* M) := by rwa [he]
    have h₁ := hq'.pull hh hm hs
    rw [he] at h₁
    have h₂ := (hu.sep hz hne).trans ((norm_sub_le_norm_sub_add_norm_sub u (t • h) z).trans
      (add_le_add h₁ (show ‖t • h - z‖ ≤ η by rw [norm_sub_rev]; exact hp)))
    have h₃ := (hh.at_most t z).trans (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 2))
    have h₄ : 0 ≤ η := (norm_nonneg _).trans hp
    linarith only [hη,h₂,h₃,mul_nonneg (Nat.cast_nonneg k) h₄]

theorem close.unique (hp : close η t h z) (hq : close η t (h ᵥ* M) v)
    (hs : Stretch B M) (hg : LatticeAction M) (hz : Grid z) (hv : Grid v)
    (hη : (B+1)*η < 1) : v = z ᵥ* M := by
  by_contra hn
  exact hη.not_ge ((hv.sep ((hg z).mpr hz) hn).trans (hp.forward hq hs))

end PMix.Window
