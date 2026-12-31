module

public import PCoeff.AxisCone
public import PCoeff.AxisAsymptotic

/-! # Finite sets of profile constraints -/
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


theorem Form.abs (h : Form K η γ H) (sl : Slice K η) :
    Form K η γ (fun b ↦ |H b|) := by
  simp only [abs_eq_max_neg]
  exact h.max h.neg sl

theorem Form.window (h : Form K η γ H) (sl : Slice K η) (a b : ℝ) :
    Decided γ (fun s ↦ H s ∈ Ioc a b) :=
  ((scalar K η γ a).lt h sl).and (h.le (scalar K η γ b) sl)

theorem every {ι : Type*} {R : ι → Ω → Prop} (S : Finset ι)
    (h : ∀ i ∈ S, Decided γ (R i)) :
    Decided γ (fun b ↦ ∀ i ∈ S, R i b) :=
  (some_of (R:=fun i b ↦ ¬ R i b) S.finite_toSet
    (fun i hi ↦ (h i hi).not)).not.congr fun b ↦ by simp

instance (k : ℕ) : Finite (Plan k) :=
  Finite.of_injective (fun P : Plan k ↦ (P.win,P.main,P.rare,P.pivot)) <| by
    rintro ⟨w,m,S,o,h₁,h₂,h₃,h₄⟩ ⟨w',m',S',o',e₁,e₂,e₃,e₄⟩ he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl,rfl,rfl,rfl⟩ := he
    rfl

end Axis

end Strand

end Hinge

end Prism
end PMix.Fixed
