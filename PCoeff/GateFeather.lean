module

public import PCoeff.GateSuffix
public import PCoeff.GateLift
public import PCoeff.GateFixed

/-! # Light contribution away from the winning interval -/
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


theorem light (L : End q P.win B C) (hδ : 0 < δ) (hx : ∀ m, 0 < x m)
    (hz : z P.win ≠ 0 ∧ ∑ i, P.lift 0 z i ≠ 0) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), 0 ≤ ∑ i, edgeZ P K η z u i →
      |z P.win| ≤ height q (edgeZ P K η z u) P.win →
        Light q P.win C δ (edgeX P K η x u) (edgeZ P K η z u) := by
  have hw := mul_pos two_pos (hx P.win)
  have hh : ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ i, i ≠ P.win →
      total q (edgeZ P K η z u) * edgeX P K η x u i ≤ δ * (|z P.win| * (2*x P.win)) := by
    refine eventually_all.mpr fun i ↦ ?_
    by_cases hi : i = P.win
    · exact Eventually.of_forall fun _ h ↦ (h hi).elim
    have hm := (((total q).continuous_of_finiteDimensional.tendsto _).comp
      (r.lifted P z)).mul (r.exterior hi x)
    rw [mul_zero] at hm
    exact (hm.eventually (ge_mem_nhds (mul_pos hδ (mul_pos (abs_pos.mpr hz.1) hw)))).mono
      fun _ h _ ↦ h
  filter_upwards [r.strict_sum P hz.2,r.suffix_limit L hδ hx,hh] with u hs hd h ht hi
  refine ⟨hs ht,hd,fun i hne ↦ (h i hne).trans ?_⟩
  rw [x_win]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hi hw.le) hδ.le

end Ray

end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
