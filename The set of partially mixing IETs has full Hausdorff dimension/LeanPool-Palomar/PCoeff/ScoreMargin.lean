module

public import PCoeff.ScoreMark

/-! # Uniform separation from finitely many discrepancy planes -/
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


def screened (z : Space k) (M : ℝ) (x : Space k) :=
  ∀ l : List (Fin k), 0 < l.length → (l.length:ℝ) ≤ 1+M → Z.mark z l x ≠ 0

include C in
theorem screen_ae [IsFiniteMeasure μ] (h : Scale D ε R) (hX : Cloud μ X D ε R)
    (hz : Varied I.b z) (M : ℝ) : ∀ᵐ x ∂μ, Z.screened z M x := by
  apply ae_all_iff.mpr
  intro l
  by_cases hl : 0 < l.length
  · exact (avoid_form h hX (Z.mark_ne C hz hl)).mono fun _ he _ _ ↦ he
  exact Eventually.of_forall fun _ ha ↦ (hl ha).elim

theorem margin (he : Z.screened z M x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ v in 𝓝 x, Clear p I.b z M (2*δ) (Z.head v) := by
  let L := {l : List (Fin k) | 0 < l.length ∧ (l.length:ℝ) ≤ 1+M}
  have hf : L.Finite := (bounded_words k ⌈1+M⌉₊).subset fun _ hl ↦
    (Nat.cast_le (α:=ℝ)).mp (hl.2.trans (Nat.le_ceil _))
  have hh : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ l ∈ L, δ < |Z.mark z l x| / 2 :=
    hf.eventually_all.mpr fun l hl ↦
      mem_nhdsWithin_of_mem_nhds (eventually_lt_nhds
        (half_pos (abs_pos.mpr (he l hl.1 hl.2))))
  obtain ⟨δ,hδ,hd⟩ := (hh.and self_mem_nhdsWithin).exists
  have hi : ∀ᶠ v in 𝓝 x, ∀ l ∈ L, 2*δ < |Z.mark z l v| :=
    hf.eventually_all.mpr fun l hl ↦
      ((Z.mark z l).continuous.abs.tendsto x).eventually (eventually_gt_nhds
        (by linarith only [hδ l hl]))
  exact ⟨δ,hd,hi.mono fun _ hv l hl hu ↦ (hv l ⟨hl,hu⟩).le⟩

end Bridge

end Mosaic

end PMix.Fixed
