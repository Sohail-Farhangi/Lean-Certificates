module

public import PCoeff.ReefOpposed
public import PCoeff.ReefSwap

/-! # Two tall terminals without a width gap -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed





namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

namespace Strand
open Mosaic PMix.Fixed.Prism.Hinge.Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

variable {R : ℝ}

variable {S : Finset (Fin k)}

open Radial
variable {α : Type*} {F₀ : Filter α} {b₀ u₀ : α → ℝ}

open Dock Return PMix.Marker
variable {δ : ℝ} {Y₀ : ℝ → Set (Joint k)}

open Shape
variable {β : Bool} {Q : ℝ}

namespace Gate
open Sector Traverse.Twins
variable {E J : List (Arrow (Fin k))}

open Defect Peak PMix.Window
variable {π : Equiv.Perm (Fin k)} {T : Shining π} {g : ℝ}


open Peak.Channeled.Spot Peak.Channeled

variable {H : Block T.row T.L T.R 1} {f b' : Fin k → ℝ}

open Riding.Sea RankBand Traverse
variable {τ : ℝ}

variable {δ' R' : ℝ}

open Basin.Moor
variable {W : List (Fin k)}

open Basin.Moor.Loch.Point Riding.Sea.Shoal
namespace Bay
variable {D₁ : List (Fin k)}


structure TwinTall (p : Rows (Fin k)) (x z : Space k) (i j : Fin k) (d R : ℝ) : Prop where
  different : i ≠ j
  top : Terminal p.top i
  bottom : Terminal p.bottom j
  left : d ≤ x i
  right : d ≤ x j
  high₁ : 1 ≤ R * (height p z i * d)
  high₂ : 1 ≤ R * (height p z j * d)

theorem high (hR : 0 ≤ R) (hb : 2*R*wallRate T*u < 1) (hc : 1 ≤ R * a) :
    2*(wallRate T*u) < a := by
  by_contra! he
  linarith only [hb,hc,mul_le_mul_of_nonneg_left he hR]

theorem elevated (hc : 0 ≤ a) (ha : 1 ≤ R * a) (T : Shining π) :
    2 ≤ margin T (levy T R) * a := by
  have h₂ : 2*R ≤ margin T (levy T R) :=
    (mul_le_mul_of_nonneg_left (show R ≤ levy T R from le_max_left ..)
      zero_le_two).trans (paired ..)
  refine le_trans (b:=2*R*a) ?_ (mul_le_mul_of_nonneg_right h₂ hc)
  rw [mul_assoc]
  simpa using mul_le_mul_of_nonneg_left ha zero_le_two

theorem TwinTall.bound (h : TwinTall p x z i j |s| R) (hp : p.Valid)
    (hc : z ∈ cone p) (hx : ∀ m, 0 < x m) (hz : ∀ m, 0 < height p z m)
    (ha : (Speed.length T.L)⁻¹ ≤ height p z ⬝ᵥ x) (ha' : height p z ⬝ᵥ x ≤ 1)
    (hd : 0 < |s|) (hR : 0 ≤ R) (hu : 0 < u) (hb : 2*R*wallRate T*u < 1)
    (hw : WindowCost p x z |s| t R (wallRate T*u)) (hh : RowCosts p x z |s| (wallRate T*u)) :
    (∃ A B C D₁, Landing T p i j A B C D₁ x z (levy T R) s u) ∧
    Opposed p z i j |s| (wallRate T*u) := by
  obtain ⟨A,B,C,D₁,hwf⟩ := wharf_of_ends hp h.top h.bottom h.different
  have he : R*|s| ≤ levy T R*|s| := mul_le_mul_of_nonneg_right (le_max_left ..) hd.le
  have hs := hh i j h.different
  rw [min_eq_right h.left,min_eq_right h.right,add_sub_cancel_right] at hs
  refine ⟨⟨A,B,C,D₁,hwf,hc,hx,hz,ha,ha',hd,h.left,h.right,
    (one_width hc hx hd.le ha' h.high₁ hR).trans he,
    (one_width hc hx hd.le ha' h.high₂ hR).trans he,?_⟩,
    opposing hc hd hs (high hR hb h.high₁) (high hR hb h.high₂)⟩
  intro m hm
  simp [Basin.outer] at hm
  have hl := hh.third hc hx hd hR h.high₁ h.high₂ h.different h.left h.right
    hm.2 hm.1 (by rwa [← mul_assoc])
  have hr := third_cost hR (mul_nonneg (zero_le_two.trans (wallRate_large T).le) hu.le)
    hw.time hw.cap (hw.after _) (hw.before _) hl
  rw [← mul_assoc] at hr
  exact hr.trans (mul_le_mul_of_nonneg_right (le_max_right ..) hu.le)

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
