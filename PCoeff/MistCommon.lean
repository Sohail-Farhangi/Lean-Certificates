module

public import PCoeff.MistSlice

/-! # Evaluating prefix masses on the smaller base -/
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


theorem lose_base (hp : p.Valid) (hx : ∀ i, 0 < x i) (σ : Side) (i : Fin k) :
    piece (p.losing σ) x i ⊆ base x := by
  cases σ
  · exact piece_subset_base hp.2.1 (fun j ↦ (hp.2.2 j).2) hx i
  exact piece_subset_base hp.1 (fun j ↦ (hp.2.2 j).1) hx i

theorem step_pole (e : Arrow (Fin k)) (l : List (Arrow (Fin k))) (w : Fin k) :
    pole (e::l) w = e.matrix ℝ *ᵥ pole l w := by
  rw [pole,pole,mulVec_mulVec]
  rfl

theorem cross_cut (h : Step p e q) (hp : p.Valid) (hw : WidthStep e x y)
    (w : Fin k) (l : List (Arrow (Fin k))) (s t : ℝ) (ht : t ∈ base y) :
    t ∈ good p x (pole (e::l) w) s ↔ t ∈ good q y (pole l w) s := by
  have hx : Widths [e] x y := ⟨y,hw,(h.width_iff.mp hw).1,rfl⟩
  rw [step_pole]
  simpa only [product,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] using
    (common (v:=pole l w) (s:=s) (.cons h (.nil _)) hp hx ht)

theorem same_prefix (h : Step p e q) (hp : p.Valid) (hw : WidthStep e x y)
    (w : Fin k) (l : List (Arrow (Fin k))) (s d : ℝ) :
    headMass (good p x (pole (e::l) w) s) (q.losing e.side) y e.loser d =
      headMass (good q y (pole l w) s) (q.losing e.side) y e.loser d :=
  left_congr (fun t ht ↦ cross_cut h hp hw w l s t
    (lose_base (h.valid hp) (h.width_iff.mp hw).1 _ _ ht)) _

end Strand

end Hinge

end Prism
end PMix.Fixed
