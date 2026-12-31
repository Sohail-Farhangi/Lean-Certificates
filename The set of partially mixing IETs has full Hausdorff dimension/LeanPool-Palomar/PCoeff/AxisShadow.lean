module

public import PCoeff.AxisCrop

/-! # The limiting window on each nonexceptional ray -/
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


namespace Axis
open Real
variable {η K : ℝ} {m n : ℕ} {a₁ t₁ : ℝ → ℝ}

variable {l r : ℕ × ℕ} {f g : ℝ → ℝ} {U V : ℝ → Prop}

variable {Ω : Type*} [MeasurableSpace Ω] {H : Ω → ℝ} {H₁ H₂ : Ω → ℝ}
    {B₁ B₂ : Ω → Prop} {γ : ℝ → Ω}
variable {J J₁ J₂ G₁ : Ω → Set ℝ}
open Defect.Riding PMix.Zip
variable {Z₁ X₁ : Ω → Fin k → ℝ}

open Plume
variable {P : Plan k}

variable {F : ℝ → Set (Joint k)}


def shadow (P : Plan k) (K η : ℝ) (F : ℝ → Set (Joint k)) :=
  {y | ∀ᶠ u in 𝓝[>] (0:ℝ), y ∈ P.pull F K (width η u) u}

theorem Tests.shadowed (h : Tests P K F) (sl : Slice K η) (y : Joint k) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), y ∈ P.pull F K (width η u) u ↔ y ∈ shadow P K η F := by
  rcases (h.point sl y).resolve with hr|hr
  · exact hr.mono fun _ hu ↦ iff_of_true hu hr
  exact hr.mono fun _ hu ↦ iff_of_false hu (fun he ↦
    (hr.and (show ∀ᶠ u in 𝓝[>] (0:ℝ), y ∈ P.pull F K (width η u) u from he)).exists.elim
      fun _ hh ↦ hh.1 hh.2)

def intensive (P : Plan k) (K : ℝ) (F : ℝ → Set (Joint k)) (η : ℝ) :=
  2*K^(k-1)*Plume.content (shadow P K η F)

theorem Tests.converges (h : Tests P K F) (sl : Slice K η) (hc : P.Envelope p K F) :
    Tendsto (fun u ↦ bill k (diced P.main F) (width η u) u)
      (𝓝[>] 0) (𝓝 (intensive P K F η)) := by
  have hl := Plume.limit P hc.valid hc.openSet (fun u ↦ P.pull F K (width η u) u)
    (shadow P K η F) (fun u ↦ hc.measurable _ _) (unit_small.mono fun _ hu ↦
      hc.applies (width_pos η hu.1) hu.1) (Eventually.of_forall (h.shadowed sl))
  refine (tendsto_const_nhds.mul hl).congr' ?_
  filter_upwards [unit_small] with u hu
  exact (P.price F sl.pos (width_pos η hu.1) hu.1).symm

end Axis

end Strand

end Hinge

end Prism
end PMix.Fixed
