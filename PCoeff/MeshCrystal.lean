module

public import PCoeff.MeshSteady
public import PCoeff.MeshRim

/-! # Separating shape, suspension and scalar inequalities -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

namespace Strand
open Mosaic Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

variable {R : ℝ}

variable {S : Finset (Fin k)}

open Radial
variable {α : Type*} {F₀ : Filter α} {b₀ u₀ : α → ℝ}


def crystal (p : Rows (Fin k)) (i j w : Fin k) (a u : ℝ) :=
  basin p i j w a u ∩ {y | y.2 ∈ interior (cone p)}

theorem crystal_iff (L : Fan p i j w) :
    (x,z) ∈ crystal p i j w a u ↔
      rim i j w a u x ∧ steady p z ∧ height p z ⬝ᵥ x ≤ 1 ∧
      (height p z ⬝ᵥ x - core i w x z) ≤ u * (height p z ⬝ᵥ x) := by
  constructor
  · rintro ⟨H,hz⟩
    change Cavity.Shard p i j w a u x z at H
    have hl := H.cheap.2.2.1
    rw [L.toLoop.jump,abs_neg,abs_of_pos (H.positive i)] at hl

    refine ⟨⟨H.positive,H.wide,H.small,H.scale,hl⟩,⟨hz,H.cheap.2.1⟩,H.unit,?_⟩
    have he := H.cheap.2.2.2
    rwa [burden_sum H.positive,L.toLoop.weight H.positive (by linarith [H.positive i])] at he
  rintro ⟨⟨hx,hw,hj,hi,hl⟩,⟨hz,hs⟩,ht,hh⟩
  refine ⟨show Cavity.Shard p i j w a u x z from
    ⟨hx,interior_subset hz,ht,⟨L.top,hs,?_,?_⟩,hw,hj,hi⟩,hz⟩
  · rwa [L.toLoop.jump,abs_neg,abs_of_pos (hx i)]
  rw [burden_sum hx,L.toLoop.weight hx (by linarith [hx i])]
  exact hh

theorem cost_iff (L : Fan p i j w) (ha : 0 < a) (hu : 0 < u) (x z : Fin k → ℝ) :
    loadAt p i j w a u x z - core i w (stretch j w a u x) (pinch i w (u/a) z) ≤
      u * loadAt p i j w a u x z ↔ fee p i j w (u/a) x z ≤ loadAt p i j w a u x z := by
  have he : core i w (stretch j w a u x) (pinch i w (u/a) z) =
      basisFee i w x z - a*x i*z w := by
    simp [core,stretch_at,ratios,L.ne,L.apart.1,pinch_at,basisFee]
  rw [he,loadAt,area_balance L ha,add_sub_cancel_left,mul_le_mul_iff_right₀ hu]

end Strand

end Hinge

end Prism
end PMix.Fixed
