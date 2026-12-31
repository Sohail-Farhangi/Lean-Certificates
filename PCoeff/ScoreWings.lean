module

public import PCoeff.ScoreFocus
public import PCoeff.MosaicUniform

/-! # Both ray sets carry ambient growth measures -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Mosaic
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Matrix Classical
open Return Radial Radial.Plant PMix.SectionMap PMix.Marker PMix.Fixed.Pencil
open Thread Thread.Wings Peak PMix.Lineage Tape
variable {p n m : ℕ} {π : Equiv.Perm (Fin (p+2))} {S : Shining π}
  {x y z v f τ : Space (p+2)} {s t u a c d D R M δ K L T : ℝ} {i j : Fin (p+2)}

open Incidence
namespace Bridge
variable (Z : Shaft S) (W : Wings S K L T n) {ε : ℝ}
  {X Y : Set (Space (p+2))} {μ ν : Measure (Space (p+2))}


theorem points_left : W.points false ⊆ slice S.R := by
  rintro _ ⟨ω,_,rfl⟩
  exact future_base S.cut _ _

theorem points_right : W.points true ⊆ source S.row S.L := by
  rintro _ ⟨ω,_,rfl⟩
  exact past_source S.cut S.standard _ _

theorem ray_left : rays (W.points false) ⊆ rays (slice S.R) :=
  image_mono (prod_mono (Subset.refl _) (points_left W))

theorem ray_right : rays (W.points true) ⊆ rays (source S.row S.L) :=
  image_mono (prod_mono (Subset.refl _) (points_right W))

theorem rich_left : Rich (p+2) (L/n) (rays (W.points false)) := by
  let F : Space (p+2) →ₗ[ℝ] ℝ := ∑ i, LinearMap.proj i
  refine (W.law false).spread (f:=F.toContinuousLinearMap) (by omega) ?_
  intro x hx
  change F x = 1
  simpa [F] using (points_left W hx).2.2

theorem rich_right : Rich (p+2) (L/n) (rays (W.points true)) := by
  refine (W.law true).spread (f:=(total S.row).toContinuousLinearMap) (by omega) ?_
  exact fun _ hx ↦ (source_base S.cut S.standard (points_right W hx)).2

end Bridge

end Mosaic

end PMix.Fixed
