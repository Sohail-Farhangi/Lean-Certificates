module

public import PCoeff.AxisPlus
public import PCoeff.AxisIntegrate

/-! # The logarithmic asymptotic without a joint corner limit -/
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


def constantTerm (P : Plan k) (K : ℝ) (F : ℝ → Set (Joint k)) :=
  (∫ η in Ico (0:ℝ) 1, intensive P K F η) * (1/log 2)

theorem asymptotic (h : Tests P K F) (hc : P.Envelope p K F) :
    Tendsto (fun u ↦ volume.real (F u) / scale k u) (𝓝[>] 0)
      (𝓝 (constantTerm P K F)) := by
  let g (u : ℝ) (m : ℕ) := bill k (diced P.main F) (point u m) u
  have hh := integrate (g:=g) (K:=2*K^(k-1)*Plume.ceiling k) (h:=intensive P K F)
    (unit_small.mono fun u hu m ↦ hc.uniform (mul_pos hu.1 (by positivity)) hu.1)
    (fun _ hη he ↦ h.converges ⟨hc.positive,hη.1,he⟩ hc)
  refine (hh.mul step_plus).congr' ?_
  filter_upwards [unit_small] with u hu
  exact (recover P F u).trans (diced_sum (i:=P.main) F (hc.meas u)
    (fun _ ha ↦ hc.finite ha hu.1) hu (fun y hy ↦ (hc.wide u hu.1 y hy).1)).symm

end Axis

end Strand

end Hinge

end Prism
end PMix.Fixed
