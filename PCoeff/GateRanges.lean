module

public import PCoeff.GateGaps

/-! # Uniform lower bound for label widths in the normalized picture -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

namespace Strand
open Mosaic PMix.Fixed.Prism.Hinge.Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

variable {R : ℝ}

variable {S : Finset (Fin k)}

open Radial
variable {α : Type*} {F₀ : Filter α} {b₀ u₀ : α → ℝ}

open Dock Return PMix.Marker
variable {δ : ℝ} {Y₀ : ℝ → Set (Joint k)}

open Shape
variable {β : Bool} {Q : ℝ}

namespace Gate
open Sector Traverse.Twins
variable {E J : List (Arrow (Fin k))}

open Dusk
variable {D b₁ : ℝ}

open Plume
variable {P : Plan k} {η K : ℝ} {F : ℝ → Set (Joint k)}


namespace Ray
variable (r : Ray K η)
include r


theorem floor (P : Plan k) (hx : ∀ i, 0 < x i) (i : Fin k) (hu : u ∈ Ioo (0:ℝ) 1) :
    u * x i ≤ edgeX P K η x u i := by
  rw [edgeX,P.expand_at]
  apply mul_le_mul_of_nonneg_right _ (hx i).le
  unfold Plan.horizontal
  split_ifs
  · linarith only [hu.2]
  · rw [Axis.tilt,mul_div_cancel₀ _ (Axis.width_pos η hu.1).ne']
    exact le_mul_of_one_le_left hu.1.le r.one
  exact le_mul_of_one_le_right hu.1.le (one_le_pow₀ (by norm_num))

theorem ranges (hx : ∀ i, 0 < x i) (ho : o ≠ P.win) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), edgeX P K η x u o < edgeX P K η x u P.win ∧
      ∀ i, speedAt u * edgeX P K η x u o < edgeX P K η x u i := by
  apply Eventually.and
  · simp only [x_win]
    exact (r.exterior ho x).eventually (gt_mem_nhds (by have := hx P.win; positivity))
  apply eventually_all.mpr
  intro i
  filter_upwards [unit_small,(r.toll ho x).eventually (gt_mem_nhds (hx i))] with u hu ht
  rw [div_lt_iff₀' hu.1] at ht
  exact ht.trans_le (r.floor P hx i hu)

end Ray

end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
