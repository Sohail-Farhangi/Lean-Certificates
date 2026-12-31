module

public import PCoeff.TrailShard
public import PCoeff.TrailShort

/-! # Pointwise domination on residual letters -/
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


theorem flag_rescale (L : Fan p i j w) (hi : m ≠ i) (hj : m ≠ j) (hw : m ≠ w)
    (hz : z ∈ cone p) (hs : 0 < s) :
    |position p.top (pinch i w s z) m| ≤ s*height p z m ∧
    |position p.bottom (pinch i w s z) m| ≤ s*height p z m := by
  obtain ⟨ht,hb⟩ := fan_still L hi hj hw z
  rw [pinch_eq,position_add,position_add,position_smul,position_smul,position_smul,
    position_smul,ht,hb,mul_zero,add_zero,add_zero,abs_mul,abs_mul,abs_of_pos hs]
  rw [abs_of_nonneg (show 0 ≤ position p.top z m from hz.1 _),
    abs_of_nonpos (show position p.bottom z m ≤ 0 from neg_nonneg.mp (hz.2 _))]
  exact ⟨mul_le_mul_of_nonneg_left (up_le hz m) hs.le,mul_le_mul_of_nonneg_left (dn_le hz m) hs.le⟩

theorem Shard.large (H : Shard p i j w a u x z) (L : Fan p i j w)
    (ha : 0 < a) (hu : 0 < u) (hi : m ≠ i) (hj : m ≠ j) (hw : m ≠ w)
    (he : x m = a * X m) :
    constraint p X (pinch i w (a/u) z) (4*((k:ℝ)+1)) m := by
  have h₁ : 1 ≤ X m := by
    apply le_of_mul_le_mul_left _ ha
    rw [mul_one,← he]
    exact H.scale.1.le.trans (H.many _ hj)
  have hs := div_pos ha hu
  have h₂ := (zero_lt_one.trans_le h₁).le
  have hh : a/u * height p z m * X m ≤ 1 := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hu,one_mul,
      mul_comm a,mul_assoc,← he]
    exact H.residual L hu hi hw
  have hv : |pinch i w (a/u) z m| ≤ a/u * height p z m := by
    rw [pinch_at,ite_eq_right (by simp [hi,hw]),abs_mul,abs_of_pos hs]
    exact mul_le_mul_of_nonneg_left (fan_mid L H.inside hi hw) hs.le
  have ht := flag_rescale L hi hj hw H.inside hs
  unfold constraint
  rw [abs_of_nonneg h₂,max_eq_right h₁]
  have hm (c : ℝ) (hc : c ≤ a/u * height p z m) : c * X m ≤ 4*((k:ℝ)+1) :=
    ((mul_le_mul_of_nonneg_right hc h₂).trans hh).trans
      (by linarith only [Nat.cast_nonneg (α:=ℝ) k])
  exact ⟨hm _ hv,hm _ ht.1,hm _ ht.2⟩

end Strand

end Hinge

end Prism
end PMix.Fixed
