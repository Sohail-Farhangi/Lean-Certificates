module

public import PCoeff.AngleTransport
public import PCoeff.AngleCompact

/-! # Uniform transversality on a charged patch -/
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

open PMix.Wedge
variable {q : Box S} {v₀ w₀ : Row S.base.dim} {j e : ℕ}


variable {Z : Shaft S} {W : Wings S K L T n} (H : Aligned Z W m u)

def sceneMap (Z : Shaft S) (m : ℕ) : Space (p+2) →L[ℝ] Space (p+2) :=
  (Matrix.toLin' (product ℝ (spell (Z.gap m)))).toContinuousLinearMap

theorem scene_map (Z : Shaft S) (m : ℕ) (x : Space (p+2)) :
    sceneMap Z m x = scene (Z.gap m) x := rfl

theorem angle :
    ∃ M δ : ℝ, 0 < M ∧ 0 < δ ∧ ∀ x ∈ H.X, ∀ v : Row S.base.dim, ‖v‖ = 1 →
      |reduced S x ⬝ᵥ v| ≤ δ →
      Cross (Z.score (m*u) u x) (normalMap S (Z.center m) v) M := by
  obtain ⟨M,δ,hM,hδ,h⟩ := uniform_angle (B:=Z.score (m*u) u) H.left.compact
    (normalMap S (Z.center m)) (sceneMap Z m)
    (fun _ hv ↦ normal_ne hv _) (fun x hx ↦ (Z.ray_scene m u (ray_left W (H.hx hx))).ne')
  refine ⟨M,δ,hM,hδ,fun x hx v hv hy ↦ h x hx v hv ?_⟩
  rwa [scene_map,Z.at_scene]

end Bridge

end Mosaic

end PMix.Fixed
