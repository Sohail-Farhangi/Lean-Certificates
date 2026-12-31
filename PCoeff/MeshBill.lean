module

public import PCoeff.MeshDCT

/-! # A bound and a corner limit for the cost per band -/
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


def bill (k : ℕ) (Y : ℝ → ℝ → Set ((Fin k → ℝ) × (Fin k → ℝ))) (a u : ℝ) :=
  volume.real (Y a u) / u^(k-1)

structure PerBand (f : ℝ → ℝ → ℝ) (c : ℝ) : Prop where
  bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ a u, 0 < a → 0 < u → |f a u - c| ≤ K
  along : ∀ a u : ℕ → ℝ, Corner atTop a u → Tendsto (fun n ↦ f (a n) (u n)) atTop (𝓝 c)

theorem crystal_bill (L : Fan p i j w) (hk : 2 ≤ k) (ha : 0 < a) (hu : 0 < u) :
    bill k (crystal p i j w) a u = 2 * volume.real (facets p i j w a u) := by
  rw [bill,measureReal_def,inflate_back L hk ha hu,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity),div_eq_iff (by positivity)]
  rw [facets,measureReal_def]
  ring

theorem crystal_regular (L : Fan p i j w) (hk : 2 ≤ k) (ho : (interior (cone p)).Nonempty) :
    PerBand (bill k (crystal p i j w)) (2 * areaOf (jewel p i j w)) := by
  constructor
  · let c := 2 * areaOf (jewel p i j w)
    refine ⟨2*volume.real (bowl p) + |c|,by positivity,fun a u ha hu ↦ ?_⟩
    apply (abs_sub _ _).trans
    rw [crystal_bill L hk ha hu,abs_of_nonneg (by positivity : 0 ≤ 2*volume.real _)]
    exact add_le_add_left (mul_le_mul_of_nonneg_left
      (measureReal_mono (facets_bowl L ha hu) (bowl_finite L.valid ho).ne) (by norm_num)) _
  intro a u h
  exact (tendsto_const_nhds.mul (h.facet_limit L ho)).congr fun t ↦
    (crystal_bill L hk (h.pos t) (h.small t)).symm

end Strand

end Hinge

end Prism
end PMix.Fixed
