module

public import PCoeff.FlintEnds
public import PCoeff.FlintReady
public import PCoeff.FlintPivot

/-! # Every test has a cut at which the wide-column test is sharp to a factor of two -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed






variable {k : ℕ} {u v : ℝ} {g : Bool} {π : Equiv.Perm (Fin k)}
namespace Peak.Channeled
open PMix.Rauzy Return Defect Suspend Fabric
open scoped Matrix
variable {C : Channeled π} {x z : Fin k → ℝ} {s t : ℝ}

namespace Spot
variable {X Y : Spot C} {H : Block C.row C.L C.R 1}


open PMix.SectionMap

variable {f : Fin k → ℝ}

open PMix.Fixed.Clock Edge Traverse Traverse.Bank


open Prism.Hinge Prism.Hinge.Strand


variable {q : Rows (Fin k)} {w i : Fin k} {l : List (Arrow (Fin k))} {y : Fin k → ℝ}

open RankBand.Harbor Traverse.Region
variable {M N : List (Arrow (Fin k))} {b : Fin k → ℝ} {a : ℝ} {j : Fin k}


open Flint

theorem choose_cut (hx : x ∈ slice C.R) (hz : z ∈ source C.row C.L) (hu : Gently C u)
    (hf : Wins H u x z f) (hh : Readied C a u) (ha : a ∈ Ioc (0:ℝ) (1/2)) :
    let d := |C.row.jump (widthMap H x) ⬝ᵥ f| / a
    let E := missed C.row (widthMap H x) f
    ∃ q M N y, M++N = spell H ∧ N ≠ [] ∧ Walk C.row M q ∧ Walk q N C.row ∧
      Widths M (widthMap H x) y ∧ Widths N y ((den H x)⁻¹ • x) ∧
      Opened d E y (height q (undo M z)) ∧ ¬ Opened (2*d) (2*E) y (height q (undo M z)) := by
  intro d E
  let S : Spot C := ⟨widthMap H x,z,(width_apply C.cut H hx).1,hz⟩
  have ht (j) : 0 < height C.row z j :=
    (fee_pos C.cut).trans_le (source_floor C.cut C.standard hz j)
  have he : E ≤ toll C*u := missed_upper C.cut C.standard C.bent C.swept S.front hz hu.1 hf.2
  have h₀ := Return.drift C.cut C.standard C.bent C.swept hu.1 S.front hz hf.2
  have hd : |C.row.jump (widthMap H x) ⬝ᵥ f| ≤ d :=
    (le_div_iff₀ ha.1).mpr (mul_le_of_le_one_right (abs_nonneg _) (by linarith [ha.2]))
  have hi := start_open (f:=f) S ((abs_nonneg _).trans hd)
    ((add_le_add he (div_le_div_of_nonneg_right h₀ ha.1.le)).trans_lt hh)
  have h₁ := exit_closed hx hz hf hd
  obtain ⟨q,M,N,y,hm,hn,h,h',hw,hv,ho,hc⟩ := pivot (C.cut.loop H) (unscaled C.cut hx H) ht
    ((abs_nonneg _).trans hd) (show 0 ≤ E from measureReal_nonneg) hi h₁
  exact ⟨q,M,N,y,hm,hn,h,h',hw,hv,by rwa [undo_height h C.standard.1],by
    rwa [undo_height h C.standard.1]⟩

end Spot
end Peak.Channeled
end PMix.Fixed
