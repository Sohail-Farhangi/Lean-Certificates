module

public import PCoeff.GlowSeparated

/-! # Two-sided scale clearance on a generic ray -/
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


namespace Glow
variable {N₀ : ℕ}


theorem wide (r : Ray K η) (P : Plan k) (p : Rows (Fin k)) (N₀ : ℕ) :
    ∀ᵐ x ∂volume, ∀ᶠ u in 𝓝[>] (0:ℝ),
      (∀ m, 0 < edgeX P K η x u m) → Roomy p P.win N₀ u (edgeX P K η x u) := by
  filter_upwards [separated r P p] with x hh
  by_cases hx : ∀ m, 0 < x m
  · have ht (m : Fin k) : ∀ᶠ u in 𝓝[>] (0:ℝ), width u * edgeX P K η x u P.win <
        edgeX P K η x u m := by
      filter_upwards [unit_small,(tiny (2*x P.win)).eventually (gt_mem_nhds (hx m))]
        with u hu hl
      rw [x_win]
      exact ((div_lt_iff₀' hu.1).mp hl).trans_le (r.floor P hx m hu)
    have hv (m : Fin k) : ∀ᶠ u in 𝓝[>] (0:ℝ), m ≠ P.win →
        Hinge.size u ^ N₀ * edgeX P K η x u m < edgeX P K η x u P.win := by
      by_cases hm : m = P.win
      · exact Eventually.of_forall fun _ h ↦ (h hm).elim
      simp only [x_win]
      exact ((r.ordinary hm x N₀).eventually (gt_mem_nhds
        (by have := hx P.win; positivity))).mono (fun _ h _ ↦ h)
    filter_upwards [hh,eventually_all.mpr ht,eventually_all.mpr hv] with u hu ha hb _
    exact ⟨ha,hu,hb⟩
  filter_upwards [unit_small] with u hu ht
  exact (hx (r.base P hu.1 ht)).elim

end Glow
end Gate
end Strand
end Hinge
end Prism
end PMix.Fixed
