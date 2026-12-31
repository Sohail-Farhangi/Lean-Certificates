module

public import PCoeff.TwinHeight
public import PCoeff.TwinMiss
public import PCoeff.SplitFades

/-! # A third narrow label makes a transported period uniformly short -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed



namespace Return
open PMix.Rauzy Pressure Matrix Finset Real
open scoped Matrix
variable {k N n m : ℕ} {r p : Rows (Fin k)} {A J l v : List (Arrow (Fin k))}

variable (C : Cut r A J)

open Radial Radial.Upper PMix.SectionMap
variable {x y z : Space k}

open PMix.Tree PMix.Tree.Branches
variable {a δ c : ℝ}

variable (M : Margin r A J a)

open Suspend PMix.Marker
variable (hs : Standard r) (hc : Clean (A++J))

open PMix.Fixed.Clock
variable {d : ℝ}

open Edge PMix.Fixed.Clock.Score
variable {B u b : ℝ} {f : Space k} {w : Block r A J n}

open PMix.Fixed.Order
variable {g : Gaps r A J} {H : Block r A J 1} {i j : Fin k}


variable (hb : Bent r) (hw : Swept r A)
open Traverse
variable {x' y' : Space k} {ε ρ : ℝ} {o : Fin k}


open PMix.Fixed.Mosaic

open scoped Classical


include C hs in
theorem tower_short (h : Walk r l p) (h' : Walk p v r) (hc : spell H = l++v)
    (hx : x ∈ slice J) (hw : Widths l (widthMap H x) y) (he : ε ≤ x j)
    (hn : y j ≤ u * y i) (hu : u < ε * (Speed.length A)⁻¹ ^ 2) :
    Short H (product ℝ l *ᵥ atom i) := by
  have hd : 0 < den H x := mass_pos (C.loop H).positiveColumns.col hx.2
  have hy := (h.width_iff.mp hw).1
  have ht : Widths v y ((den H x)⁻¹ • x) := by
    have hg := unscaled C hx H
    rw [hc] at hg
    obtain ⟨h₀,h₁⟩ := ((h.append h').width_iff.mp hg)
    rw [product_append,← mulVec_mulVec] at h₁
    exact h'.width_iff.mpr ⟨h₀,by
      apply Function.Injective.of_comp (f:=undo l) (g:=fun a ↦ product ℝ l *ᵥ a)
        (by rw [show (undo l) ∘ (fun a ↦ product ℝ l *ᵥ a) = id from funext (cancel' h)]
            exact Function.injective_id)
      exact (h.width_iff.mp hw).2.symm.trans h₁⟩
  have hj : ε ≤ den H x * y j := he.trans ((inv_mul_le_iff₀ hd).mp (width_mono ht j))
  have hf := fee_pos C
  intro z hz o
  rw [transport_area h hs.1,dot_atom]
  have hb := (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (den_le C H hx) hf.le).trans (dual_floor C hs H hz)) hf.le).trans
    (boost_min C hs hz H o)
  apply lt_of_mul_lt_mul_right _ (hy i).le
  have ha := after_tower C hs h hz i (width_apply C H hx).1 hw
  apply lt_of_mul_lt_mul_left _ ((hy j).trans_le hn).le
  linarith only [mul_lt_mul_of_pos_right hu (hy i),
    mul_le_mul_of_nonneg_right hj (mul_nonneg (sq_nonneg (Speed.length A)⁻¹) (hy i).le),
    mul_le_mul_of_nonneg_left hn (mul_pos (mul_pos hd (sq_pos_of_pos hf)) (hy i)).le,
    mul_le_mul_of_nonneg_right hb (mul_pos (hy i) ((hy j).trans_le hn)).le,
    mul_le_mul_of_nonneg_right ha ((hy j).trans_le hn).le]

end Return
end PMix.Fixed
