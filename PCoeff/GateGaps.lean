module

public import PCoeff.GateExterior
public import PCoeff.GateDistances

/-! # Widths stay away from accidental endpoint matches -/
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


theorem gap (P : Plan k) (p : Rows (Fin k)) :
    ∀ᵐ x ∂volume, ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ o, o ≠ P.win →
      Uncrowded p (edgeX P K η x u) (speedAt u * edgeX P K η x u o) := by
  have hh : ∀ᵐ x ∂volume, ∀ o, ∀ i j, ∀ᶠ u in 𝓝[>] (0:ℝ), o ≠ P.win →
      (∃ y, diff p .top i j y ≠ 0) →
        k*(speedAt u * edgeX P K η x u o) < |diff p .top i j (edgeX P K η x u)| := by
    refine ae_all_iff.mpr fun o ↦ ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ ?_
    by_cases ho : o = P.win
    · exact Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ h ↦ (h ho).elim
    by_cases hd : ∃ y, diff p .top i j y ≠ 0
    · filter_upwards [r.distances P _ hd] with x hx
      apply (hx (fun u ↦ k*(speedAt u * edgeX P K η x u o)) ?_).mono
      · exact fun _ h _ _ ↦ h
      simpa only [mul_div_assoc,mul_zero] using (r.toll ho x).const_mul (k:ℝ)
    exact Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ _ h ↦ (hd h).elim
  filter_upwards [hh] with x hx
  refine eventually_all.mpr fun o ↦ ?_
  have ht := eventually_all.mpr fun i ↦ eventually_all.mpr (hx o i)
  exact ht.mono fun _ h ho i j ↦ h i j ho

end Ray

end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
