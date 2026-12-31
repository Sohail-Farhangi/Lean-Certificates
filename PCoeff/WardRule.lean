module

public import PCoeff.FilFan
public import PCoeff.FogDetect
public import PCoeff.ShapeSign

/-! # A width protection rule for an initial segment of the two rows -/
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


def Whole (A : List (Fin k)) := A.Nodup ∧ ∀ m, m ∈ A

theorem Whole.strict (h : Whole A) (hx : ∀ m, 0 < x m) (i : Fin k) :
    position A x i < ∑ m, x m := by
  rw [← spanLen_full h.1 h.2]
  exact (lt_add_of_pos_right _ (hx i)).trans_le (Shape.tip0 (h.2 i) fun m ↦ (hx m).le)

theorem Whole.unique (h : Whole A) (hx : ∀ m, 0 < x m)
    (he : tip A x i = tip A x j) : i = j := by
  unfold tip at he
  let t := max (position A x i) (position A x j)
  have ht : t < position A x i + x i :=
    max_lt (lt_add_of_pos_right _ (hx i)) (by linarith only [he,hx j])
  exact piece_unique (t:=t) hx ⟨le_max_left _ _,ht⟩ ⟨le_max_right _ _,ht.trans_eq he⟩
    (h.2 i) (h.2 j)

def Ward (A B : List (Fin k)) (x : Fin k → ℝ) (i : Fin k) (d : ℝ) :=
  ∀ m, tip A x m = position A x i →
    d ≤ x m ∧ (tip B x m = ∑ j, x j → ∀ n, tip A x n = ∑ j, x j → d ≤ x n)

theorem Ward.of_link (ha : Whole A) (hb : Whole B) (hx : ∀ m, 0 < x m)
    (ht : tip A x j = position A x i) (hw : d ≤ x j)
    (he : tip B x w = ∑ m, x m) (hn : w ≠ j) : Ward A B x i d := by
  intro m hm
  obtain rfl := ha.unique hx (hm.trans ht.symm)
  exact ⟨hw,fun h ↦ False.elim (hn (hb.unique hx (he.trans h.symm)))⟩

theorem width_le (hs : WidthStep e x Y) (m : Fin k) : Y m ≤ x m := by
  by_cases he : m = e.winner
  · subst m
    rw [hs.2.2.1]
    exact sub_le_self _ (hs.1 _).le
  exact (hs.2.2.2 _ he).le

end Strand

end Hinge

end Prism
end PMix.Fixed
