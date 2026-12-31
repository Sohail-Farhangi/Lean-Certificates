module

public import PCoeff.FlagBracket
public import PCoeff.CommonPart

/-! # Uniform improvement of a bracket at a complete return -/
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


theorem gap_reduce {a b : ℝ} (h : Bracket p x y D L U)
    (ha : a = c*(total p (x-L • y)/total p y))
    (hb : b = c*(total p (U • y-x)/total p y)) :
    U-b-(L+a) = (1-c)*(U-L) := by
  rw [ha,hb,map_sub,map_smul,map_sub,map_smul,smul_eq_mul,smul_eq_mul]
  have ht := h.pos
  field_simp
  ring

theorem Near.pass (h : Near p x y η R) (hJ : Walk p J p) (hv : Walk p v p) (hp : p.Valid)
    (hs : ∀ i j, 0 < product ℝ J i j)
    (hc : 0 < c) (hc₁ : c ≤ 1) (hc' : c * Speed.length J ≤ 1)
    (hg : 2 * total p y ≤ total p (undo (J++v) y)) :
    Near p (undo (J++v) x) (undo (J++v) y) η ((1-c/2)*R) := by
  obtain ⟨D,L,U,h,hL,hU⟩ := h
  let a := c*(total p (x-L • y)/total p y)
  let b := c*(total p (U • y-x)/total p y)
  let X := undo (J++v) x
  let Y := undo (J++v) y
  let E := D/2+c*(U-L)
  have h₁ := remove_step hJ hv hp hs h.right h.pos h.low h.slack hc hc' h.bound_low hg
  have h₂ := remove_step hJ hv hp hs h.right h.pos h.high h.slack hc hc' h.bound_high hg
  have he : U-b-(L+a) = (1-c)*(U-L) := gap_reduce h rfl rfl
  have hD := h.slack
  have ht := h.pos
  have hgap := sub_nonneg.mpr h.le
  refine ⟨E,L+a,U-b,⟨undo_cone (hJ.append hv) hp h.left,
    undo_cone (hJ.append hv) hp h.right,(by positivity : 0 < 2*total p y).trans_le hg,
    add_nonneg (by positivity) (mul_nonneg hc.le hgap),?_,?_⟩,
    hL.trans (le_add_of_nonneg_right (mul_nonneg hc.le
      (div_nonneg h.low.total_nn ht.le))),?_⟩
  · rw [map_sub,map_smul] at h₁
    change Loose p (X-(L+a) • Y) (E*total p Y)
    rw [add_smul,← sub_sub]
    exact h₁
  · rw [map_sub,map_smul] at h₂
    change Loose p ((U-b) • Y-X) (E*total p Y)
    rw [sub_smul,sub_right_comm]
    exact h₂
  rw [he]
  unfold E
  have hβ : 0 ≤ 1-c/2 := by linarith
  linarith only [mul_le_mul_of_nonneg_left hU hβ,mul_le_mul_of_nonneg_right hc₁ hD]

end Suspend

end PMix.Fixed
