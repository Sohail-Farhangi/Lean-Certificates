module

public import PCoeff.AxisForm

/-! # Boolean tests on a measurable curve family -/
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

theorem decision (γ : ℝ → Ω) (b : Prop) : Decided γ (fun _ ↦ b) :=
  ⟨MeasurableSet.const _,fixed_const _⟩

theorem Decided.and (h : Decided γ B₁) (g : Decided γ B₂) :
    Decided γ (fun x ↦ B₁ x ∧ B₂ x) := ⟨h.meas.inter g.meas,h.settles.and g.settles⟩

theorem Decided.or (h : Decided γ B₁) (g : Decided γ B₂) :
    Decided γ (fun x ↦ B₁ x ∨ B₂ x) := ⟨h.meas.union g.meas,h.settles.or g.settles⟩

theorem Decided.not (h : Decided γ B₁) :
    Decided γ (fun x ↦ ¬ B₁ x) := ⟨h.meas.compl,h.settles.not⟩

theorem Decided.congr (h : Decided γ B₁) (he : ∀ x, B₁ x ↔ B₂ x) :
    Decided γ B₂ := (show B₁ = B₂ from funext fun x ↦ propext (he x)) ▸ h

theorem Form.le (h : Form K η γ H₁) (g : Form K η γ H₂) (sl : Slice K η) :
    Decided γ (fun x ↦ H₁ x ≤ H₂ x) :=
  ⟨measurableSet_le h.meas g.meas,sl.le h.poly g.poly⟩

theorem Form.lt (h : Form K η γ H₁) (g : Form K η γ H₂) (sl : Slice K η) :
    Decided γ (fun x ↦ H₁ x < H₂ x) :=
  ⟨measurableSet_lt h.meas g.meas,sl.lt h.poly g.poly⟩

end Axis

end Strand

end Hinge

end Prism
end PMix.Fixed
