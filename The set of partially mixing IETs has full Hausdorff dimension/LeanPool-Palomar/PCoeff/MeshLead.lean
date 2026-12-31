module

public import PCoeff.MeshSame
public import PCoeff.MeshLast

/-! # The limiting coefficient for every window family between the two tests -/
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


variable {Y₀ : ℝ → Set (Joint k)}

theorem bill_general (L : Fan p i j w) (hk : 2 ≤ k) (ha : 0 < a) (hu : 0 < u)
    (Y : ℝ → ℝ → Set (Joint k)) :
    bill k Y a u = 2 * volume.real (inflate i j w a u ⁻¹' Y a u) := by
  rw [bill,measureReal_def,inflate_back L hk ha hu,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity),div_eq_iff (by positivity),measureReal_def]
  ring

theorem Settle.per (h : Settle p i j w Y₀) (L : Fan p i j w) (hk : 2 ≤ k)
    (ho : (interior (cone p)).Nonempty) :
    PerBand (bill k (diced i Y₀)) (2 * areaOf (jewel p i j w)) := by
  have hm (a u) (ha : 0 < a) (hu : 0 < u) :
      inflate i j w a u ⁻¹' diced i Y₀ a u ⊆ bowl p :=
    Subset.trans (preimage_mono (h.small a u ha hu)) (facets_bowl L ha hu)
  constructor
  · let c := 2 * areaOf (jewel p i j w)
    refine ⟨2*volume.real (bowl p) + |c|,by positivity,fun a u ha hu ↦ ?_⟩
    apply (abs_sub _ _).trans
    rw [bill_general L hk ha hu,abs_of_nonneg (by positivity : 0 ≤ 2*volume.real _)]
    exact add_le_add_left (mul_le_mul_of_nonneg_left
      (measureReal_mono (hm _ _ ha hu) (bowl_finite L.valid ho).ne) (by norm_num)) _
  intro a u hc
  have hl := area_converges L.valid ho _ _ (fun t ↦ (h.meas_diced (a t) (u t)).preimage
    (inflate i j w (a t) (u t)).continuous_of_finiteDimensional.measurable)
    (fun t ↦ hm _ _ (hc.pos t) (hc.small t)) (h.same L hc)
  exact (tendsto_const_nhds.mul hl).congr fun t ↦
    (bill_general L hk (hc.pos t) (hc.small t) _).symm

theorem Settle.finite_diced (h : Settle p i j w Y₀) (L : Fan p i j w) (hk : 2 ≤ k)
    (ho : (interior (cone p)).Nonempty) (hu : 0 < u) (ha : 0 < a) :
    volume (diced i Y₀ a u) ≠ ∞ := by
  have hs : diced i Y₀ a u ⊆ basin p i j w a u :=
    (h.small a u ha hu).trans inter_subset_left
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (bowl_finite L.valid ho).ne) ((measure_mono hs).trans (basin_bound L hk ha hu))

def leading (p : Rows (Fin k)) (i j w : Fin k) :=
  2 * areaOf (jewel p i j w) / Real.log 2

theorem Settle.limit (h : Settle p i j w Y₀) (L : Fan p i j w) (hk : 2 ≤ k)
    (ho : (interior (cone p)).Nonempty) :
    Tendsto (fun u ↦ volume.real (Y₀ u) / scale k u) (𝓝[>] 0) (𝓝 (leading p i j w)) := by
  refine (h.per L hk ho).enlarged.congr' ?_
  filter_upwards [unit_small] with u hu
  exact (diced_sum Y₀ (h.meas u) (fun _ ha ↦ h.finite_diced L hk ho hu.1 ha) hu
    (h.span _ hu.1)).symm

end Strand

end Hinge

end Prism
end PMix.Fixed
