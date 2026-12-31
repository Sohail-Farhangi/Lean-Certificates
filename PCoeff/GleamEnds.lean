module

public import PCoeff.GleamFlash
public import PCoeff.MeshLead

/-! # Inclusion of each homogeneous window in the finite envelope -/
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
open Mosaic Thread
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


def globe (p : Rows (Fin k)) (i j w : Fin k) (u : ℝ) :=
  Dock.region p (flash p i j w u) (readWidth w)

theorem globe_meas (p : Rows (Fin k)) (i j w : Fin k) (u : ℝ) :
    MeasurableSet (globe p i j w u) :=
  (adm_open p).measurableSet.inter ((event_unit p (flash_event p i j w u)).meas.inter
    (measurableSet_Ioc.preimage (read_gauge p w (flash p i j w u)).meas))

theorem Cheap.tip_cost (hc : Cheap p w x z u) (L : Fan p i j w)
    (hx : ∀ m, 0 < x m) (hz : z ∈ cone p) :
    height p z w * x j ≤ u * (height p z ⬝ᵥ x) := by
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (hx j).le)
    (fan_notch L L.apart.1.symm L.apart.2.symm hc hx hz)
  have he : tip p.top z i = position p.top z j := by
    obtain ⟨A,hA⟩ := L.tail
    have hn := L.valid.1
    rw [hA] at hn ⊢
    exact link_of_split hn z
  rw [L.toLoop.height_w,height_eq]
  have hi := hz.1 i
  have hj := hz.2 j
  unfold tip at he
  unfold Suspend.up at hi ⊢
  unfold dn at hj ⊢
  linarith

theorem globe_ends (L : Fan p i j w) (_hk : 3 ≤ k) (_ho : (interior (cone p)).Nonempty)
    (hu : 0 < u) (hy : (x,z) ∈ globe p i j w u) :
    x i ∈ Ioc u 1 ∧ x j ≤ 4*u := by
  obtain ⟨⟨hx,hz⟩,⟨⟨hc,_,hs,hl⟩,_⟩,hw⟩ := hy
  change ∀ m, 0 < x m at hx
  change z ∈ interior (cone p) at hz
  change Cheap p w x z u at hc
  change x w ∈ Ioc (1:ℝ) 2 at hw
  change u * (height p z ⬝ᵥ x) < height p z w * x i at hs
  change height p z ⬝ᵥ x < 2 * (height p z w * x w) at hl
  have hg := interior_subset (s:=cone p) hz
  have ht : 2*x i < x w := by
    have hh := hc.2.2.1
    rwa [L.toLoop.jump,abs_neg,abs_of_pos (hx i)] at hh
  have hp : height p z w * x w ≤ height p z ⬝ᵥ x :=
    Finset.single_le_sum (f:=fun m ↦ height p z m * x m)
      (fun m _ ↦ mul_nonneg (height_nn hg _) (hx m).le) (Finset.mem_univ w)
  have he : 0 < height p z w := by
    by_contra! hn
    linarith only [hl,hp,mul_nonpos_of_nonpos_of_nonneg hn (hx w).le]
  refine ⟨⟨?_,by linarith [hw.2]⟩,?_⟩
  · apply lt_of_mul_lt_mul_left _ he.le
    have hn := mul_le_mul_of_nonneg_left hp hu.le
    nlinarith only [hs,hn,mul_lt_mul_of_pos_left hw.1 (mul_pos hu he)]
  have hj := hc.tip_cost L hx hg
  apply le_of_mul_le_mul_left _ he
  nlinarith only [hj,mul_lt_mul_of_pos_left hl hu,
    mul_le_mul_of_nonneg_left hw.2 (mul_pos hu he).le]

end Strand

end Hinge

end Prism
end PMix.Fixed
