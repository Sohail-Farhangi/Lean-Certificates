module

public import PCoeff.LineageAtlas
public import PCoeff.EntryOrder

/-! # Products of grouped first-return matrices -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Lineage

open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy PMix.SectionMap Matrix
open PMix.Fixed.Peak PMix.Fixed.Clock PMix.Fixed.Radial.Plant PMix.Fixed.Return
open scoped Matrix
variable {n : ℕ}

namespace Atlas
variable (U : Atlas n)


theorem mat_positive (i : Fin U.m) (a b) : 0 < U.mat i a b := by
  obtain ⟨v,hv⟩ := spelling (U.label i).word (U.label i).pos
  rw [mat,pulse,hv]
  exact (U.ch.cut.lp a b).trans_le (Fixed.Order.entry_right _ _ _ _)

theorem path_walk (w : List (Fin U.m)) : Walk U.ch.row (U.path w) U.ch.row := by
  induction w with
  | nil => exact .nil _
  | cons i w ih => exact (U.ch.cut.loop (U.label i).word).append ih

theorem path_matrix (w : List (Fin U.m)) :
    product ℝ (U.path w) = multiply U.mat w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change product ℝ (U.pulse i ++ U.path w) = U.mat i * multiply U.mat w
    rw [product_append,ih]; rfl

theorem route_walk (ω : ℕ → Fin U.m) (b : ℕ) :
    Walk U.init.base (U.route ω b) U.ch.row :=
  U.init.walk.append (U.path_walk _)

theorem route_matrix (ω : ℕ → Fin U.m) (b : ℕ) :
    product ℝ (U.route ω b) = U.initial * multiply U.mat (word ω b) := by
  rw [route,product_append,path_matrix]; rfl

theorem route_height (ω : ℕ → Fin U.m) (b : ℕ) :
    Window.height U.mat U.initialHeight ω b = (1 : Row (n+2)) ᵥ* product ℝ (U.route ω b) := by
  rw [Window.height,initialHeight,vecMul_vecMul,U.route_matrix]

end Atlas

end PMix.Lineage
