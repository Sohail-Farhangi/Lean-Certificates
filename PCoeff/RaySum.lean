module

public import PCoeff.RayCharge

/-! # The fan density and its upper sequence -/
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

open Shape
variable {β : Bool} {Q : ℝ}

open Anchor
variable {E J : List (Arrow (Fin k))} {ρ : ℝ}


def flashes (p : Rows (Fin k)) (E J : List (Arrow (Fin k))) (u : ℝ) :=
  ⋃ h : Anchor p, h.broad E J u

def coefficient (p : Rows (Fin k)) (E J : List (Arrow (Fin k))) :=
  ∑' h : Anchor p, h.coeff / (normalizer p E J).toReal

def chargeSum (p : Rows (Fin k)) (E J : List (Arrow (Fin k))) (u : ℝ) :=
  ∑' h : Anchor p, (h.upperVol u).toReal / scale k u / (normalizer p E J).toReal

theorem chargeSum_limit (hs : Standard p) (hk : 3 ≤ k) (E J : List (Arrow (Fin k))) :
    Tendsto (chargeSum p E J) (𝓝[>] 0) (𝓝 (coefficient p E J)) := by
  let _ := Fintype.ofFinite (Anchor p)
  unfold chargeSum coefficient
  simp only [tsum_fintype]
  exact tendsto_finsetSum _ fun h _ ↦ (h.upper_limit hs hk).div_const _

theorem flashes_bound (K : Return.Cut p E J) (hs : Standard p) (hc : Clean (E++J))
    (hk : 3 ≤ k) (hu : u ∈ Ioo (0:ℝ) 1) :
    (pairedLaw p E J).real (flashes p E J u) / scale k u ≤ chargeSum p E J u := by
  have := law_one K hs
  let _ := Fintype.ofFinite (Anchor p)
  rw [chargeSum,tsum_fintype]
  refine (div_le_div_of_nonneg_right (measureReal_iUnion_fintype_le _) (scale_pos k hu).le).trans ?_
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun h _ ↦ ?_
  rw [div_right_comm _ (scale k u) (normalizer p E J).toReal]
  exact div_le_div_of_nonneg_right (h.charged K hs hc hk hu) (scale_pos k hu).le

end Strand

end Hinge

end Prism
end PMix.Fixed
