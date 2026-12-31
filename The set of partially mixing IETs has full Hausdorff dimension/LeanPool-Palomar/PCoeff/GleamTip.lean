module

public import PCoeff.GleamIsolate
public import PCoeff.GleamLast

/-! # Separation and the precise small-width ratio at an isolated visit -/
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


variable {Q : ℝ}

theorem spark_min (hs : (x,z) ∈ spark p i j w δ Q u)
    (m : Fin k) : x j ≤ x m := by
  by_cases h : m = j
  · exact h.symm ▸ le_rfl
  exact (hs.2.1.2 m h).1

theorem spark_tip (L : Fan p i j w) (_hk : 3 ≤ k) (hx : ∀ m, 0 < x m)
    (hz : z ∈ interior (cone p)) (hu : 0 < u) (hs : (x,z) ∈ spark p i j w δ Q u) :
    x j < 2*u*x w := by
  have hf : (x,z) ∈ flash p i j w u := hs.1.1
  obtain ⟨hc,_,_,hh⟩ := hf

  change Cheap p w x z u at hc
  change height p z ⬝ᵥ x < 2 * (height p z w * x w) at hh
  have hj := hc.tip_cost L hx (interior_subset hz)
  apply lt_of_mul_lt_mul_left _ (height_nn (interior_subset hz) w)
  exact hj.trans_lt ((mul_lt_mul_of_pos_left hh hu).trans_eq (by ring))

theorem spark_bound (L : Fan p i j w) (hk : 3 ≤ k) (hx : ∀ m, 0 < x m)
    (hz : z ∈ interior (cone p)) (hu : u ∈ Ioo (0:ℝ) 1)
    (hs : (x,z) ∈ spark p i j w δ Q u) (m : Fin k) (hm : m ≠ j) :
    x j ≤ Hazard.thin u * x m := by
  have ht := spark_tip L hk hx hz hu.1 hs
  have hb : shortScale u * x w < x i := hs.2.2.1
  have hg : x i ≤ size u * x m := (hs.2.1.2 m hm).2
  have hv : x j * (size u)^2 ≤ x m := by
    have hh : x j ≤ 4*u*x w := ht.le.trans (by nlinarith only [mul_pos hu.1 (hx w)])
    apply le_of_mul_le_mul_left _ (steps_pos hu)
    refine le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hh (sq_nonneg _)) (steps_pos hu).le) ?_
    exact (show size u * (4*u*x w*size u^2) = shortScale u*x w by
      unfold shortScale; ring).le.trans (hb.le.trans hg)
  rw [Hazard.thin,inv_pow,inv_mul_eq_div,le_div_iff₀ (pow_pos (steps_pos hu) _)]
  exact hv

theorem spark_largest (L : Fan p i j w) (hk : 3 ≤ k) (hx : ∀ m, 0 < x m)
    (hz : z ∈ interior (cone p)) (hu : 0 < u)
    (hs : (x,z) ∈ spark p i j w δ Q u) (m : Fin k) (hm : m ≠ w) :
    x m < x w := by
  have ht := spark_tip L hk hx hz hu hs
  have hf : 4*u*x m < x j := hs.2.1.1 m hm
  exact lt_of_mul_lt_mul_left (show 2*u*x m < 2*u*x w by
    nlinarith only [ht,hf,mul_pos hu (hx m)]) (by positivity)

end Strand

end Hinge

end Prism
end PMix.Fixed
