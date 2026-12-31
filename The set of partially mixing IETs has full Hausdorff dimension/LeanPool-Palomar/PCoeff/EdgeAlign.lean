module

public import PCoeff.EdgeToll

/-! # A single prescribed class works throughout the earlier cylinder -/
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


include C hs

theorem high_align (w : Block r A J n) (hx : Normalized x) (hz : z ∈ source r A)
    (hh : Above r x (Suspend.act r (spell w) z) f B)
    (hb : 0 < b) (hu : b + toll A n ≤ B)
    {D : Finset (List (Fin k))}
    (hd : ∀ j, j ∈ D ↔ j ∈ eligible r (product ℝ (spell w) *ᵥ f)) (t : ℝ) (ht : 0 < t) :
    Aligned r (t • widthMap w x) (height r z) D b := by
  have : NeZero k := C.ne
  let i : Fin k := 0
  have hi := (hh.1 i).trans ((single_le_sum (fun j _ ↦ (hx.1 j).le) (mem_univ i)).trans_eq hx.2)
  obtain ⟨ha,he⟩ := toll_estimate C hs w hx hz
  have hw := before (C.loop w) hs (source_base C hs hz) hx.1 hh.1 rfl hd hh.2
  have hm : b * (height r z ⬝ᵥ (product ℝ (spell w) *ᵥ x)) ≤
      power r D (product ℝ (spell w) *ᵥ x) (height r z) := by
    linarith only [hw,hi,he,mul_le_mul_of_nonneg_right hu ha.le]
  have hf := fits_class hd (nonempty_of_power ((mul_pos hb ha).trans_le hm))
  have hw' : Widths (spell w) (product ℝ (spell w) *ᵥ x) x :=
    (C.loop w).width_iff.mpr ⟨hx.1,rfl⟩
  have hx' : x ∈ simplex k := ⟨fun i ↦ (hx.1 i).le,hx.2⟩
  have hd' : 0 < den w x := mass_pos (C.loop w).positiveColumns.col hx'
  have h := aligned_scale hs (fun i ↦ (hx.1 i).trans_le (width_mono hw' i)) hf hm
    (div_pos ht hd')
  rw [width_map C w hx',smul_smul,div_mul_cancel₀ _ hd'.ne'] at h
  exact h

end Return

end PMix.Fixed
