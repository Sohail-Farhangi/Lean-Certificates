module

public import PCoeff.GateEdge
public import PCoeff.DuskGaps

/-! # The winning suspension coordinate survives the limiting linear change -/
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

open Dusk
variable {D b₁ : ℝ}

open Plume
variable {P : Plan k} {η K : ℝ} {F : ℝ → Set (Joint k)}



theorem fixed_axis (P : Plan k) (t : ℝ) :
    P.lift t (Pi.single P.win 1) = Pi.single P.win 1 := by
  have hr : P.rise t (Pi.single P.win 1) = Pi.single P.win 1 := by
    funext i
    rw [P.rise_at]
    by_cases he : i = P.win
    · subst i
      simp [Plan.vertical,Plan.rest,Plan.outer,P.pivot_first.2.symm]
    simp [Pi.single_eq_of_ne he]
  funext i
  rw [Plan.lift,LinearMap.comp_apply,hr,reflect_at,gather_single,ite_eq_right P.clear]
  split
  · subst i
    simp [P.pivot_first.2]
  rfl

theorem generic_sums (P : Plan k) :
    ∀ᵐ z ∂volume, z P.win ≠ 0 ∧ ∑ i, P.lift 0 z i ≠ 0 := by
  let D : ProbeSpace k := (gather Finset.univ).comp (P.lift 0)
  let G : ProbeSpace k := LinearMap.proj P.win
  filter_upwards [vanish G,vanish D] with z hz ht
  constructor
  · intro he
    have hh := hz he (Pi.single P.win 1)
    simp [G] at hh
  intro he
  have hh : D z = 0 := by simpa only [D,LinearMap.comp_apply,gather_at] using he
  have hf := ht hh (Pi.single P.win 1)
  simp [D,fixed_axis,gather_single] at hf

end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
