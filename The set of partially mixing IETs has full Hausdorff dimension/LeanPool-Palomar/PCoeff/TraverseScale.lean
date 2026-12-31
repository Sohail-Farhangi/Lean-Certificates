module

public import PCoeff.TraverseCompare
public import PCoeff.LevelWidths
public import PCoeff.SplitFades
public import PCoeff.TourEquip

/-! # The uniform alphabet comparison on compact exit cones -/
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

include C

theorem unscaled (hx : x ∈ slice J) (H : Block r A J 1) :
    Widths (spell H) (widthMap H x) ((den H x)⁻¹ • x) := by
  have hd : 0 < den H x := mass_pos (C.loop H).positiveColumns.col hx.2
  rw [(C.loop H).width_iff,mulVec_smul,width_map C H hx.2,inv_smul_smul₀ hd.ne']
  exact ⟨fun i ↦ mul_pos (inv_pos.mpr hd) ((slice_normal C hx).1 i),rfl⟩

theorem wide_scale (hr : Rail r i) (hx : x ∈ slice J) (hd : Distinct r i x ε)
    (he : 0 < ε) (H : Block r A J 1) :
    Wide r i ((den H x)⁻¹ • x) ((den H x)⁻¹ * ε) := by
  have ht := inv_pos.mpr (show 0 < den H x from mass_pos (C.loop H).positiveColumns.col hx.2)
  refine ⟨hr,((C.loop H).width_iff.mp (unscaled C hx H)).1,
    fun j ↦ mul_le_mul_of_nonneg_left (hd.1 j) ht.le,?_,mul_pos ht he⟩
  rw [position_smul,Pi.smul_apply,smul_eq_mul,← mul_add]
  exact mul_le_mul_of_nonneg_left hd.2.1 ht.le

include hs in
theorem transfer_width (hr : Rail r i) (he : 0 < ε)
    (hd : ∀ z ∈ slice J, Distinct r i z ε) (hx : x ∈ slice J) (hx' : x' ∈ slice J)
    (hf : Short H f) :
    ε^2 * Traverse.missed r (widthMap H x') f ≤ Traverse.missed r (widthMap H x) f := by
  have hx₀ : 0 < den H x := mass_pos (C.loop H).positiveColumns.col hx.2
  have hx₁ : 0 < den H x' := mass_pos (C.loop H).positiveColumns.col hx'.2
  have hu (j) : ((den H x')⁻¹ • x') j ≤ (den H x')⁻¹ := by
    have hn := slice_normal C hx'
    exact mul_le_of_le_one_right (inv_pos.mpr hx₁).le
      ((Finset.single_le_sum (fun j _ ↦ (hn.1 j).le) (mem_univ j)).trans_eq hn.2)
  obtain ⟨z,hz⟩ := source_exists C hs
  have ht : Rapid r r (spell H) f :=
    ⟨z,fun j ↦ (fee_pos C).trans_le (source_floor C hs hz j),hf z hz⟩
  have h := Traverse.comparison (C.loop H) hs.1 (unscaled C hx H) (unscaled C hx' H)
    (slice_normal C (width_apply C H hx).1) (slice_normal C (width_apply C H hx').1)
    (wide_scale C hr hx (hd x hx) he H) (wide_scale C hr hx' (hd x' hx') he H) ht hu
  have hb : ε * den H x ≤ den H x' :=
    (mul_le_mul_of_nonneg_left (den_le C H hx) he.le).trans (den_lower C H (hd x' hx').1)
  rw [mul_assoc,inv_mul_le_iff₀ hx₀,← mul_assoc,← div_eq_mul_inv] at h
  have hc : ε * (den H x / den H x') ≤ 1 := by
    rw [← mul_div_assoc,div_le_one hx₁]
    exact hb
  refine (le_trans ?_ (mul_le_of_le_one_left (show 0 ≤ Traverse.missed r (widthMap H x) f
    from measureReal_nonneg) hc))
  rw [sq,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left h he.le

end Return
end PMix.Fixed
