module

public import PCoeff.AxisProfile
public import PCoeff.AxisTable

/-! # The terminal primitive event before choosing a gauge -/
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

open Dock Defect.Riding.Barrier

def key (p : Rows (Fin k)) (i : Fin k) (C : List (Fin k)) (u : ℝ) :=
  {a : Joint k | (0 ≤ ∑ m, a.2 m) ∧ 0 < spanLen C a.1 ∧ 2*spanLen C a.1 < a.1 i ∧
    height p a.2 ⬝ᵥ a.1 < 2*(height p a.2 i*a.1 i) ∧
    Ports.loss p a.1 a.2 i C ≤ u*(height p a.2 ⬝ᵥ a.1)}

theorem key_test (he : End p i B C) (hx : Forms K η γ X₁) (hz : Forms K η γ Z₁)
    (sl : Slice K η) (ht : Form K η γ H) :
    Decided γ (fun b ↦ (X₁ b,Z₁ b) ∈ key p i C (H b)) := by
  have hv : Form K η γ (fun b ↦ spanLen C (X₁ b)) := by
    simp_rw [span_vector]
    exact hx.dot (X₁:=fun _ ↦ vector C) fun _ ↦ scalar ..
  have hw := form_sum (D:=fun m b ↦ Z₁ b m) Finset.univ fun m _ ↦ hz m
  have hh := hz.high p
  exact ((scalar ..).le hw sl).and (((scalar ..).lt hv sl).and
    ((((scalar ..).mul hv).lt (hx i) sl).and
      (((hh.dot hx).lt ((scalar ..).mul ((hh i).mul (hx i))) sl).and
        (test sl hx hz he ht))))

end Axis

end Strand

end Hinge

end Prism
end PMix.Fixed
