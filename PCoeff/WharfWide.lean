module

public import PCoeff.WharfLow

/-! # The long-gap estimate from one wide letter -/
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



namespace Basin
open Cavity Plume
variable {D : ProbeSpace k} {P : Module.End ℝ (Space k)} {Q : Space k}

namespace Moor
variable {G : Set (Joint k)} {Y V₀ : Space k} {S : Finset (Fin k)} {K : ℝ}

namespace Loch
variable {I F Z H₀ : Finset (Fin k)} {b₀ B₀ : ℝ}

namespace Point
variable {B₁ B₂ : List (Fin k)}

open Defect.Riding.Sea.Shoal
variable {D₁ : List (Fin k)}


theorem from_gap (i : Fin k) (hn : B.Nodup) (hd : 0 < d)
    (hh : d < 2*spanLen B x) : ∃ m ∈ B, d ≤ 2*k*x m := by
  by_contra! he
  have hc : (B.toFinset.card : ℝ) ≤ k := by
    exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  have ht : ∑ m ∈ B.toFinset, 2*(k:ℝ)*x m ≤ ∑ _m ∈ B.toFinset, d :=
    Finset.sum_le_sum fun m hm ↦ (he m (List.mem_toFinset.mp hm)).le
  rw [← Finset.mul_sum,List.sum_toFinset _ hn,Finset.sum_const,nsmul_eq_mul] at ht
  have hk : 0 < (k:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  unfold spanLen at hh
  linarith only [ht,mul_le_mul_of_nonneg_right hc hd.le,mul_lt_mul_of_pos_left hh hk]

theorem wide_letter (hh : Sloped p i j I x z R u) (hs : FrameSize p i x z R s)
    (hc : z ∈ cone p) (hu : 0 ≤ u) (hm : m ∈ outer i j)
    (hw : |s| ≤ 2*k*x m) :
    |position p.top z m| * x i ≤ cost R*u*(height p z ⬝ᵥ x) := by
  have hr := zero_le_one.trans hh.unit
  have ht := mul_le_mul_of_nonneg_right hw (hh.width i).le
  have he : x i ≤ R * x m := by
    apply le_of_mul_le_mul_left _ hs.nonzero
    linarith only [ht,mul_le_mul_of_nonneg_right hs.cap (hh.width m).le]
  have h₁ : |position p.top z m| ≤ height p z m := by
    exact (prefix_le hc m).1
  apply le_trans (mul_le_mul_of_nonneg_right h₁ (hh.width i).le)
  have h₀ := mul_le_mul_of_nonneg_left he (hh.tall m).le
  rw [cost]
  linarith only [h₀,mul_le_mul_of_nonneg_left (hh.spent _ hm) hr,
    mul_nonneg (mul_nonneg (sq_nonneg R) hu) hh.area.le]
end Point

end Loch


end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
