module

public import PCoeff.GateApart

/-! # The rare set gives a nonempty pinched collection -/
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


theorem rare_limit (hi : i ∈ P.rare) (hx : ∀ m, 0 < x m) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), edgeX P K η x u i ≤ speedAt u * edgeX P K η x u P.win := by
  have _ := r.pos
  have hh := size_top.atTop_mul_const (show 0 < 2*x P.win by have := hx P.win; positivity)
  filter_upwards [unit_small,hh.eventually (eventually_ge_atTop (K*x i))] with u hu ht
  rw [x_rare hi hu.1,x_win,speedAt]
  linarith only [mul_le_mul_of_nonneg_left ht hu.1.le]

theorem pinches (P : Plan k) (hx : ∀ m, 0 < x m) :
    ∀ᶠ u in 𝓝[>] (0:ℝ),
      Pinched (edgeX P K η x u) P.win P.rare (Hazard.thin u) (speedAt u) := by
  have hi := eventually_all.mpr fun i ↦ show ∀ᶠ u in 𝓝[>] (0:ℝ),
      (i ∈ P.rare → edgeX P K η x u i ≤ speedAt u * edgeX P K η x u P.win) ∧
      (i ∉ P.rare → k * (speedAt u * edgeX P K η x u P.win) ≤ Hazard.thin u * edgeX P K η x u i)
      from by
        by_cases hm : i ∈ P.rare
        · exact (r.rare_limit hm hx).mono fun _ hu ↦ ⟨fun _ ↦ hu,fun h ↦ (h hm).elim⟩
        exact (r.apart_limit hm hx).mono fun _ hu ↦ ⟨fun h ↦ (hm h).elim,fun _ ↦ hu⟩
  exact hi.mono fun _ hu ↦ ⟨⟨_,P.mem⟩,P.clear,fun i ↦ (hu i).1,fun i ↦ (hu i).2⟩

end Ray

end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
