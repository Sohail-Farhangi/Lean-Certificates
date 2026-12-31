module

public import PCoeff.TrailAnchor

/-! # Normalized fan windows and pointwise control of every vertical coordinate -/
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


structure Shard (p : Rows (Fin k)) (i j w : Fin k) (a u : ℝ)
    (x z : Fin k → ℝ) : Prop where
  positive : ∀ m, 0 < x m
  inside : z ∈ cone p
  unit : height p z ⬝ᵥ x ≤ 1
  cheap : Cheap p w x z u
  wide : x w ∈ Ioc (1:ℝ) 2
  small : x j ≤ 4*u
  scale : x i ∈ Ioc a (2*a)
  many : ∀ m, m ≠ j → x i ≤ x m

theorem Shard.residual (H : Shard p i j w a u x z) (L : Fan p i j w) (hu : 0 < u)
    (hi : m ≠ i) (hw : m ≠ w) : height p z m * x m ≤ u :=
  (fan_notch L hi hw H.cheap H.positive H.inside).trans (mul_le_of_le_one_right hu.le H.unit)

theorem Shard.control (H : Shard p i j w a u x z) (L : Fan p i j w)
    (ha : 0 < a) (hu : 0 < u) (m : Fin k) :
    |pinch i w (a/u) z m| ≤ 1 := by
  have hh := fan_anchor L H.inside H.cheap.2.1 H.positive H.wide.1 H.unit
  rw [pinch_at]
  split
  next he =>
    simp only [Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl|rfl
    · exact hh.1
    exact hh.2
  next he =>
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at he
    rw [abs_mul,abs_of_pos (div_pos ha hu)]
    by_cases hj : m = j
    · subst m
      exact scale_pin hu H.scale.1.le ((H.cheap.spine L H.positive H.inside).trans
        (mul_le_of_le_one_right hu.le H.unit)) (abs_nonneg _)
    exact scale_pin hu (H.scale.1.le.trans (H.many _ hj))
      ((mul_le_mul_of_nonneg_right (fan_mid L H.inside he.1 he.2)
        (H.positive _).le).trans (H.residual L hu he.1 he.2)) (abs_nonneg _)

end Strand

end Hinge

end Prism
end PMix.Fixed
