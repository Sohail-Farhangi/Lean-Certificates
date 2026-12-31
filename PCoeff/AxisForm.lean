module

public import PCoeff.AxisCompare

/-! # Measurability and polynomial behavior along a fixed test curve -/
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

structure Form (K η : ℝ) (γ : ℝ → Ω) (H : Ω → ℝ) : Prop where
  meas : Measurable H
  poly : Poly K η (fun u ↦ H (γ u))

structure Decided (γ : ℝ → Ω) (U : Ω → Prop) : Prop where
  meas : MeasurableSet {b | U b}
  settles : Settled (fun u ↦ U (γ u))

theorem scalar (K η : ℝ) (γ : ℝ → Ω) (a : ℝ) :
    Form K η γ (fun _ ↦ a) := ⟨measurable_const,const ..⟩

theorem Form.add (h : Form K η γ H₁) (g : Form K η γ H₂) :
    Form K η γ (fun x ↦ H₁ x + H₂ x) :=
  ⟨h.meas.add g.meas,h.poly.add g.poly⟩

theorem Form.neg (h : Form K η γ H₁) :
    Form K η γ (fun x ↦ -H₁ x) := ⟨h.meas.neg,h.poly.neg⟩

theorem Form.sub (h : Form K η γ H₁) (g : Form K η γ H₂) :
    Form K η γ (fun x ↦ H₁ x - H₂ x) :=
  ⟨h.meas.sub g.meas,h.poly.sub g.poly⟩

theorem Form.mul (h : Form K η γ H₁) (g : Form K η γ H₂) :
    Form K η γ (fun x ↦ H₁ x * H₂ x) :=
  ⟨h.meas.mul g.meas,h.poly.mul g.poly⟩

theorem Form.min (h : Form K η γ H₁) (g : Form K η γ H₂) (sl : Slice K η) :
    Form K η γ (fun x ↦ min (H₁ x) (H₂ x)) :=
  ⟨h.meas.min g.meas,sl.min h.poly g.poly⟩

theorem Form.max (h : Form K η γ H₁) (g : Form K η γ H₂) (sl : Slice K η) :
    Form K η γ (fun x ↦ max (H₁ x) (H₂ x)) :=
  ⟨h.meas.max g.meas,sl.max h.poly g.poly⟩

end Axis

end Strand

end Hinge

end Prism
end PMix.Fixed
