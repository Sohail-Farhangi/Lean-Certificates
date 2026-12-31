module

public import PCoeff.ScoreDifference
public import PCoeff.ScoreRadial

/-! # Selection of a regular slope at support points -/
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

theorem col_regular (h : Separated I a₀ b₀ c₀)
    (he : Z.contrast a₀ b₀ x ≠ 0) (t : ℝ) : Z.score t 0 x ≠ 0 := by
  intro hh
  rw [Z.contrast_apply h.one h.two x t,hh] at he
  exact he (sub_self _)

include C in
theorem regular_ae [IsFiniteMeasure ν] (h : Scale D ε R) (hY : Cloud ν Y D ε R)
    (hc : Separated I a₀ b₀ c₀) (he : Z.contrast a₀ b₀ x ≠ 0) :
    ∀ᵐ y ∂ν, 0 < Z.gain x y → Triple (Z.score (Z.fee x y / Z.gain x y) 0) x := by
  filter_upwards [avoid_form h hY (Z.col_regular hc he (1/3))] with y hy hg
  apply Z.triple C hc _ he
  intro ht
  apply hy
  rw [Z.score_apply,zero_mul,sub_zero,sub_eq_zero]
  exact (div_eq_iff hg.ne').mp ht

include C hs hb hw in
theorem ceiling (hX : IsCompact X) (hY : IsCompact Y) (hx : X ⊆ rays (slice J))
    (hy : Y ⊆ rays (source p A)) :
    ∃ V : ℝ, ∀ x ∈ X, ∀ y ∈ Y, Z.fee x y / Z.gain x y < V := by
  obtain ⟨T,hT⟩ := (hX.prod hY).bddAbove_image
    ((kernel_cont Z.fee).continuousOn.div (kernel_cont Z.gain).continuousOn
      (fun _ h ↦ (Z.ray_pos C hs hb hw (hx h.1) (hy h.2)).1.ne'))
  exact ⟨T+1,fun x hx y hy ↦ (hT (mem_image_of_mem _ (show (x,y) ∈ X ×ˢ Y from ⟨hx,hy⟩))).trans_lt
    (lt_add_one T)⟩

end Bridge

end Mosaic

end PMix.Fixed
