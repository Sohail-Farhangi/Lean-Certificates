module

public import PCoeff.SplitPrice

/-! # A successful return must escape the shortest exit interval -/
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


include C hs

theorem exit_pos (hy : y ∈ source r A) (H : Block r A J 1) (i : Fin k) :
    0 < height r (undo (spell H) y) i :=
  ((fee_pos C).trans_le (source_floor C hs hy i)).trans_le
    (height_mono (C.loop H) hs.1 (source_base C hs hy).1 i)

theorem beyond (hx : x ∈ slice J) (hy : y ∈ source r A) (hu : u < 1)
    (hh : Wins H u x y f) :
    ∃ i, x i < den H x * |r.jump (widthMap H x) ⬝ᵥ f| := by
  have hd : 0 < den H x := mass_pos (C.loop H).positiveColumns.col hx.2
  have he : Widths (spell H) (widthMap H x) ((den H x)⁻¹ • x) := by
    rw [(C.loop H).width_iff,mulVec_smul,width_map C H hx.2,inv_smul_smul₀ hd.ne']
    exact ⟨fun i ↦ mul_pos (inv_pos.mpr hd) ((slice_normal C hx).1 i),rfl⟩
  obtain ⟨i,hi⟩ := escape (C.loop H) hs.1 he (exit_pos C hs hy H) (hh.1 y hy)
    (positive_score C hs hu (width_apply C H hx).1 hy hh.2)
  exact ⟨i,(inv_mul_lt_iff₀ hd).mp hi⟩

end Return

end PMix.Fixed
