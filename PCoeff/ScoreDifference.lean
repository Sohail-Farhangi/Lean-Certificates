module

public import PCoeff.ScoreRank

/-! # Generic contrast between two coordinate tests -/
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

variable {X Y E : Set (Space k)} {μ ν : Measure (Space k)} {ε V₀ : ℝ}


variable {a₀ b₀ c₀ : Fin k}

def contrast (i j : Fin k) := Z.fee.flip (Z.colY i) - Z.fee.flip (Z.colY j)

theorem contrast_apply (hi : i ≠ I.b) (hj : j ≠ I.b) (x : Space k) (t : ℝ) :
    Z.contrast i j x = Z.score t 0 x (Z.colY i) - Z.score t 0 x (Z.colY j) := by
  rw [Z.score_apply,Z.score_apply,Z.gain_col hi,Z.gain_col hj]
  change Z.fee x (Z.colY i) - Z.fee x (Z.colY j) = _
  ring

include C
theorem contrast_ne (h : Separated I a₀ b₀ c₀) : Z.contrast a₀ b₀ ≠ 0 := by
  intro he
  have e := Z.contrast_apply h.one h.two (Z.colX a₀) 0
  rw [he,Z.score_col C h.one h.one,Z.score_col C h.one h.two] at e
  simp [h.ab] at e

theorem triple (h : Separated I a₀ b₀ c₀) (ht : t ≠ 1/3)
    (he : Z.contrast a₀ b₀ x ≠ 0) : Triple (Z.score t 0) x := by
  rw [Z.contrast_apply h.one h.two x t] at he
  by_cases e : Z.score t 0 x (Z.colY a₀) = 0
  · exact Z.triple_first C h.swap ht (fun eg ↦ he (by rw [e,eg,sub_zero]))
  exact Z.triple_first C h ht e

end Bridge

end Mosaic

end PMix.Fixed
