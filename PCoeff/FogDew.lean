module

public import PCoeff.FogSpray
public import PCoeff.StrandCover

/-! # Finite union of the bounded width-ratio exceptions -/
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


def dew (p : Rows (Fin k)) (E J : List (Arrow (Fin k))) (w : Fin k) (R u : ℝ) :=
  ⋃ q : Charts p, spray p q.val E J w R u

theorem dew_bound (C : Cut p E J) (hs : Standard p) (hc : Clean (E++J))
    (hk : 3 ≤ k) (hr : 0 < R) (w : Fin k) (hz : ∀ i, 0 < height p z i) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u ∈ Ioc (0:ℝ) 1,
      normalizer p E J * pairedLaw p E J (dew p E J w R u) ≤
        ENNReal.ofReal (K*u^(k-1)) := by
  let _ := Fintype.ofFinite (Charts p)
  choose K hK hb using fun q : Charts p ↦ spray_bound C hs hc q.property hk hr w hz
  refine ⟨∑ q, K q,Finset.sum_nonneg (fun q _ ↦ hK q),?_⟩
  intro u hu
  refine (mul_le_mul_of_nonneg_left (measure_iUnion_le _) bot_le).trans ?_
  rw [tsum_fintype,Finset.mul_sum,Finset.sum_mul,
    ENNReal.ofReal_sum_of_nonneg (fun q _ ↦ mul_nonneg (hK q) (pow_nonneg hu.1.le _))]
  exact Finset.sum_le_sum fun q _ ↦ hb q u hu

end Strand

end Hinge

end Prism
end PMix.Fixed
