module

public import PCoeff.GatePure

/-! # The total suffix width tends to zero -/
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


theorem tiny_suffix (hn : P.win ∉ C) (x : Fin k → ℝ) :
    Tendsto (fun u ↦ spanLen C (edgeX P K η x u)) (𝓝[>] 0) (𝓝 0) := by
  induction C with
  | nil => simp [spanLen]
  | cons i C ih =>
    simp only [List.mem_cons,not_or] at hn
    have hh := (r.exterior (Ne.symm hn.1) x).add (ih hn.2)
    rw [add_zero] at hh
    exact hh

theorem suffix_limit (L : End q P.win B C) (hδ : 0 < δ) (hx : ∀ m, 0 < x m) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), spanLen C (edgeX P K η x u) ≤ δ * edgeX P K η x u P.win := by
  have hh := L.valid.2.1
  rw [L.bottom] at hh
  have hn := (List.nodup_cons.mp (List.nodup_append'.mp hh).2.1).1
  simp only [x_win]
  exact (r.tiny_suffix hn x).eventually (ge_mem_nhds (mul_pos hδ (mul_pos two_pos (hx _))))

end Ray

end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
