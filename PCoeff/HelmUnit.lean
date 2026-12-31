module

public import PCoeff.KeelDetect
public import PCoeff.StrandVector

/-! # A single column has indivisible absolute period -/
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

open Defect Peak PMix.Window
variable {π : Equiv.Perm (Fin k)} {T : Shining π} {g : ℝ}


open Peak.Channeled.Spot Peak.Channeled

variable {H : Block T.row T.L T.R 1} {f b' : Fin k → ℝ}

open Riding.Sea RankBand Traverse
variable {τ : ℝ}

variable {δ' R' : ℝ}

open Basin.Moor
variable {W : List (Fin k)}


namespace Bay
variable {D₁ : List (Fin k)}

open Harbor Flint
namespace Helm
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}


theorem unit_bound (hp : p.Valid) (i : Fin k) :
    ‖height p (Pi.single i 1)‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro j
  rw [Real.norm_eq_abs,abs_le,height_eq,Suspend.up,dn]
  have hh (a : Fin k) : 0 ≤ (0 : Fin k → ℝ) a := le_rfl
  rcases Shape.rank0 hp.1 hh (hp.2.2 i).1 (hp.2.2 j).1 with h|⟨h,_⟩ <;>
    rcases Shape.rank0 hp.2.1 hh (hp.2.2 i).2 (hp.2.2 j).2 with g|⟨g,_⟩ <;>
    rw [h,g] <;> norm_num

theorem pole_grid (M : List (Arrow (Fin k))) (w : Fin k) : Grid (pole M w) := by
  have h := vector_grid (itinerary M w)
  rw [transported,vector_one] at h
  exact h

theorem indivisible (h : Walk p M q) (hp : p.Valid) (hg : Grid f)
    (hc : 1 ≤ c) (he : height p (pole M i) = height p (c • f))
    (hn : height q (Pi.single i 1) ≠ 0) : c = 1 := by
  let F := height p f ᵥ* product ℝ M
  have hv : Grid F := (h.lattice _).mpr (grid_height _ hg)
  have hu : height q (Pi.single i 1) = c • F := by
    change row p (pole M i) = row p (c • f) at he
    rw [map_smul] at he
    rw [height_walk h hp]
    change row p (pole M i) ᵥ* product ℝ M = _
    rw [he,smul_vecMul]
    rfl
  have hf : F ≠ 0 := by
    intro hh
    rw [hh,smul_zero] at hu
    exact hn hu
  have h₀ := zero_le_one.trans hc
  have h₁ := unit_bound (h.valid hp) i
  rw [hu,norm_smul,Real.norm_eq_abs,abs_of_nonneg h₀] at h₁
  exact le_antisymm ((le_mul_of_one_le_right h₀ (hv.lower hf)).trans h₁) hc

end Helm

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
