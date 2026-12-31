module

public import PCoeff.ScoreMargin
public import PCoeff.ScoreGeneric

/-! # A charged patch avoiding all exceptional tests -/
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


include C hs hb hw

theorem focus [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : Scale D ε R) (h₁ : Cloud μ X D ε R) (h₂ : Cloud ν Y D ε R)
    (hX : X ⊆ rays (slice J)) (hY : Y ⊆ rays (source p A))
    (hne : I.A ≠ I.B) (hz : Varied I.b z) (M : ℝ)
    (hc : ∀ x ∈ X, ∀ y ∈ Y, Z.fee x y / Z.gain x y < V₀) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ X' ⊆ X, (∀ x ∈ X', Clear p I.b z M (2*δ) (Z.head x)) ∧
    ∃ Y' ⊆ Y, ∃ α β : Measure (Space k),
      IsFiniteMeasure α ∧ IsFiniteMeasure β ∧ Cloud α X' D ε R ∧ Cloud β Y' D ε R ∧
      ∃ s ∈ Ioo (0:ℝ) V₀, ∃ N L : ℝ, 0 < L ∧ ∃ n : ℕ,
      ∀ᶠ q : ℝ × ℝ in 𝓝 (s,0), Charged α β X' (Z.score q.1 q.2) N L n := by
  obtain ⟨i,j,hij⟩ := separated hne

  have ha : ∀ᵐ x ∂μ, x ∈ μ.support := Measure.support_mem_ae
  have hb' : ∀ᵐ y ∂ν, y ∈ ν.support := Measure.support_mem_ae
  obtain ⟨x,hx,hx',hd,he⟩ := (ha.and (h₁.support.and
    ((avoid_form h h₁ (Z.contrast_ne C hij)).and (Z.screen_ae C h h₁ hz M)))).exists
  obtain ⟨y,hy,hy',hr⟩ :=
    (hb'.and (h₂.support.and (Z.regular_ae C h h₂ hij hd))).exists
  obtain ⟨δ,hδ,hm⟩ := Z.margin he
  obtain ⟨hg,hp⟩ := Z.ray_pos C hs hb hw (hX hx') (hY hy')
  obtain ⟨X',hX',ht⟩ := supply (H:=Z.baseForm)
    (E:={v | Clear p I.b z M (2*δ) (Z.head v)})
    h h₁ h₂ hx hy hg rfl (div_pos hp hg) (hc x hx' y hy') (hr hg) hm
  exact ⟨δ,hδ,X',hX'.trans inter_subset_left,fun _ hv ↦ (hX' hv).2,ht⟩

end Bridge

end Mosaic

end PMix.Fixed
