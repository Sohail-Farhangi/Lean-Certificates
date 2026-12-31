module

public import PCoeff.AbsoluteOffers

/-! # A full set of loop-product ratios implies separation -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Absolute
open PMix.Fixed.Suspend PMix.Rauzy PMix.Window Matrix Finset
open scoped Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {e f : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {x y z : Fin k → ℝ} {t : ℝ} {i j : Fin k}

variable {s : Finset (Fin k)}

namespace Frame
variable (B : Frame p)

open PMix.Wedge

open PMix.Fixed.Order
variable {a b : Fin k} {L R : List (Fin k)}


variable {B} {ι : Type} {A : ι → Square B.dim} {M : Square B.dim}
open Set

theorem Offers.separating (h : B.Offers A M) (hb : IsUnit M)
    (hA : ∀ i, IsUnit (A i)) (hp : Axis p a b L R) : Separating A := by
  intro S hs ht V hv hthin x y hz
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hb
  have hi : IsUnit M⁻¹ :=
    ⟨⟨M⁻¹,M,Matrix.nonsing_inv_mul _ hd,Matrix.mul_nonsing_inv _ hd⟩,rfl⟩
  have hh : Stable B.symp (pull M⁻¹ V) := by
    apply B.dir_stable hp
    intro i t
    obtain ⟨a,l,v,ha,he⟩ := h i
    have hw (w) : Permutes S (multiply A w) := Permutes.words (fun j ↦ ⟨hA j,ht j⟩) w
    have hc := (hw l).mul ((hw v).inverse hs)
    rw [he] at hc
    have hq := hc.conjugate hb (bend_unit (B.skew_symp hp.1) _ _)
    exact hq.bend_all (hs.image _) (B.skew_symp hp.1) ha (mem_image_of_mem _ hv) t
  have hm : cross (x ᵥ* M) (y ᵥ* M) ∈ pull M⁻¹ V := by
    change push M⁻¹ (cross (x ᵥ* M) (y ᵥ* M)) ∈ V
    rwa [← push_cross,push_inverse hb]
  have he := hh.zero (B.symp_unit hp.1) (B.skew_symp hp.1) (hthin.pull hi) hm
  rw [← push_cross] at he
  rw [← push_inverse hb (cross x y),he,map_zero]

end Frame

end Absolute

end PMix.Fixed
