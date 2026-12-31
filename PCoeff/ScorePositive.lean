module

public import PCoeff.ScorePencil
public import PCoeff.MosaicBetter
public import PCoeff.MosaicRaw

/-! # Strict positivity of the single-lap loss -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Mosaic
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Matrix Classical
open Return Radial PMix.SectionMap PMix.Marker PMix.Fixed.Pencil
variable {k n m : ℕ} {r p : Rows (Fin k)} {A J l b q : List (Arrow (Fin k))}
  {x y z v f τ : Space k} {s t u a c d D R M δ : ℝ} {i j w o : Fin k}
  {U V : List (Fin k)} {H : Block p A J 1}

variable (C : Return.Cut p A J) (hs : Standard p) (hb : Bent p) (hw : Swept p A)

namespace Bridge
variable {I : Marks p} (Z : Bridge p A J I)

open Incidence


include C hs
theorem wins_named (hx : x ∈ slice J) (hn : 0 < n) (ht : Z.target n x y u) :
    Wins (Z.gap n) u x y (product ℝ Z.front *ᵥ atom I.b) := by
  have ha := span_stretch (zero_lt_one.trans_le (Z.period_one C hx)) (Z.head_pos C hx _) hn
  refine first_wins C hs Z.pad I.axis ((Z.grow n).1.append C.left) (Z.form n)
    (fun i j ↦ (C.lp i j).trans_le (entry_right _ _ _ _)) (Z.sized_pos C hx n)
    (Z.actual n x) hx ?_ (Z.equation ht)
  rw [sized,period_stretch (rail_of I.axis)]
  exact ha.1.trans ha.2

include hb hw in
theorem fee_pos' (hx : x ∈ slice J) (hy : y ∈ source p A) :
    0 < Z.fee x y := by
  by_contra! he
  let u := Z.fee x y / (height p y ⬝ᵥ scene (Z.gap 1) x)
  have ha := area_pos C hs (Z.gap 1) hx hy
  have hu : u ≤ 0 := div_nonpos_of_nonpos_of_nonneg he ha.le
  have hh := Z.wins_named C hs hx Nat.one_pos
    (y:=y) (u:=u) (show Z.target 1 x y u from (div_mul_cancel₀ _ ha.ne').symm)
  have hh' : Wins (Z.gap 1) 0 x y (product ℝ Z.front *ᵥ atom I.b) :=
    ⟨hh.1,hh.2.1,(mul_le_mul_of_nonneg_right (sub_le_sub_left hu 1)
      ((fee_pos C).trans_le (area_normal C hs (width_apply C (Z.gap 1) hx).1 hy).1).le).trans
        hh.2.2⟩
  have hr := raw_drift C hs hb hw hx hy le_rfl hh'
  rw [atom_jump Z.pad.walk I.axis.1 (Z.actual 1 x),(rail_of I.axis).jump,sized,
    period_stretch (rail_of I.axis),zero_mul,mul_zero,abs_nonpos_iff,neg_eq_zero] at hr
  exact (zero_lt_one.trans_le (Z.period_one C hx)).ne' hr

end Bridge

end Mosaic

end PMix.Fixed
