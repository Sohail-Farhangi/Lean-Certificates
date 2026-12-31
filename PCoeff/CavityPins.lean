module

public import PCoeff.CavityCover
public import PCoeff.TrailHold
public import PCoeff.InkMask

/-! # Relaxing the lower width constraints in the main fan profile -/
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
open Mosaic PMix.Fixed.Prism.Hinge.Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

namespace Cavity
variable {f g : Fin k → ℕ} {N₀ : ℕ}

structure Shard (p : Rows (Fin k)) (i j w : Fin k) (a u : ℝ)
    (x z : Fin k → ℝ) : Prop where
  positive : ∀ m, 0 < x m
  inside : z ∈ cone p
  unit : height p z ⬝ᵥ x ≤ 1
  cheap : Cheap p w x z u
  wide : x w ∈ Ioc (1:ℝ) 2
  small : x j ≤ 4*u
  scale : x i ∈ Ioc a (2*a)

theorem Shard.residual (H : Shard p i j w a u x z) (L : Fan p i j w) (hu : 0 < u)
    (hi : m ≠ i) (hw : m ≠ w) : height p z m * x m ≤ u :=
  (fan_notch L hi hw H.cheap H.positive H.inside).trans (mul_le_of_le_one_right hu.le H.unit)


theorem Shard.pins (H : Shard p i j w a u x z) (L : Fan p i j w)
    (ha : 0 < a) (hu : 0 < u) :
    |pinch i w (a/u) z i| ≤ 1 ∧ |pinch i w (a/u) z j| ≤ 1 ∧
    |pinch i w (a/u) z w| ≤ 1 ∧ |position p.top (pinch i w (a/u) z) i| ≤ 1 := by
  have hh := fan_anchor L H.inside H.cheap.2.1 H.positive H.wide.1 H.unit
  have ht := scale_pin hu H.scale.1.le ((H.cheap.spine L H.positive H.inside).trans
    (mul_le_of_le_one_right hu.le H.unit)) (abs_nonneg _)
  have hs := div_pos ha hu
  have hp : position p.top (select i w z) i = 0 := by
    obtain ⟨A,hA⟩ := L.tail
    have hn := L.valid.1
    rw [hA] at hn ⊢
    rw [suffix_position hn]
    refine (Ink.blank (fun m hm ↦ ?_)).1
    have he := hn.disjoint hm
    simp [select,show m ≠ i from fun h ↦ he (by simp [h]),
      show m ≠ w from fun h ↦ he (by simp [h])]
  refine ⟨by simpa [pinch_at] using hh.1,by simpa [pinch_at,L.apart.1.symm,L.apart.2.symm,abs_mul,abs_of_pos hs] using ht,by simpa [pinch_at] using hh.2,?_⟩
  rw [pinch_eq,position_add,position_smul,position_smul,hp,mul_zero,add_zero,abs_mul,
    abs_of_pos hs,abs_of_nonneg (show 0 ≤ position p.top z i from H.inside.1 i)]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hs.le) ht
  change Suspend.up p z i ≤ |z j|
  linarith only [H.inside.2 w,fan_sum L z,neg_le_abs (z j)]

end Cavity

end Strand

end Hinge

end Prism
end PMix.Fixed
