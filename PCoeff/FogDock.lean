module

public import PCoeff.FogWindow

/-! # Bounding the stationary volume of the bounded-ratio chart -/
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

open Dock Return PMix.Marker Radial
variable {R : ℝ} {E J : List (Arrow (Fin k))} {H : Block p E J 1}


theorem dock_patch (hk : 1 ≤ k) (hr : 0 < R) (hu : 0 ≤ u) (w : Fin k) :
    region p (bounded p w R u) (readWidth w) ⊆ patch p (2*R^2) (1/R) u := by
  rintro ⟨x,z⟩ ⟨⟨hx,hz⟩,⟨⟨⟨hw,hs⟩,ha⟩,hh⟩⟩
  have hm : x w ∈ Ioc (1:ℝ) 2 := hh
  have ht : height p z ⬝ᵥ x ≤ 1 := ha.2
  have hh' : ∀ i, 1/R ≤ x i := fun i ↦
    (div_le_iff₀' hr).mpr (hm.1.le.trans (hw i).1)
  have hz' : z ∈ cone p := interior_subset hz
  constructor
  · rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    change ‖x i‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_pos (hx i)]
    refine (hw i).2.trans ((mul_le_mul_of_nonneg_left hm.2 hr.le).trans_eq ?_)
    field_simp
  refine Scarce.mem ?_ hk hz' (cap_height hz' ht (by positivity) hh')
  intro i j hij
  change duel p i j z ≤ _
  have he := (hs i j hij).trans (mul_le_of_le_one_right (mul_nonneg hr.le hu) ht)
  change duel p i j z * x w ≤ R*u at he
  rw [one_div,div_inv_eq_mul,mul_comm u]
  exact (le_mul_of_one_le_right (add_nonneg (le_min (hz'.1 i) (hz'.1 j))
    (le_min (hz'.2 i) (hz'.2 j))) hm.1.le).trans he

end Strand

end Hinge

end Prism
end PMix.Fixed
