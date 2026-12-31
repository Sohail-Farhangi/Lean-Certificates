module

public import PCoeff.AxisPath

/-! # The dyadic crop is fixed along each logarithmic ray -/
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

theorem cropped (P : Plan k) (K η : ℝ) (F : ℝ → Set (Joint k)) (y : Joint k) (hu : 0 < u) :
    y ∈ P.pull F K (width η u) u ↔ (path P K η y u).2 ∈ F u ∧ y.1 P.main ∈ Ioc (1:ℝ) 2 := by
  have hw := width_pos η hu
  change ((path P K η y u).2 ∈ F u ∧
    P.expand (width η u) (tilt K η u) y.1 P.main ∈ Ioc (width η u) (2*width η u)) ↔ _
  rw [P.expand_at,Plan.horizontal,ite_eq_right P.ne,ite_eq_right P.away,mem_Ioc,mem_Ioc,
    mul_comm (2:ℝ),mul_le_mul_iff_right₀ hw]
  exact and_congr_right' (and_congr_left' (by
    conv_lhs => lhs; rw [← mul_one (width η u)]
    exact mul_lt_mul_iff_right₀ hw))

def Tests (P : Plan k) (K : ℝ) (F : ℝ → Set (Joint k)) :=
  ∀ η, Slice K η → ∀ y, Decided (path P K η y) (fun b ↦ b.2 ∈ F b.1)

theorem Tests.point (h : Tests P K F) (sl : Slice K η) (y : Joint k) :
    Settled (fun u ↦ y ∈ P.pull F K (width η u) u) := by
  refine ((h η sl y).settles.and (fixed_const (y.1 P.main ∈ Ioc (1:ℝ) 2))).congr ?_
  filter_upwards [unit_small] with u hu
  exact (cropped P K η F y hu.1).symm

end Axis

end Strand

end Hinge

end Prism
end PMix.Fixed
