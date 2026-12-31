module

public import PCoeff.AxisGeneric
public import PCoeff.AxisRules

/-! # Monomials with separated powers -/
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

def mono (K η : ℝ) (l : ℕ × ℕ) (u : ℝ) :=
  width η u ^ l.1 * tilt K η u ^ l.2

theorem mono_rate (hK : 0 < K) (hη : 0 ≤ η) (l : ℕ × ℕ) :
    Rate (mono K η l) (degree η l) :=
  ((width_rate hη).pow _).mul ((tilt_rate hK hη).pow _)

theorem mono_add (K η : ℝ) (l r : ℕ × ℕ) (u : ℝ) :
    mono K η (l+r) u = mono K η l u * mono K η r u := by
  simp only [mono,Prod.fst_add,Prod.snd_add,pow_add]
  ring

def Poly (K η : ℝ) (f : ℝ → ℝ) :=
  ∃ (ι : Type) (_fi : Fintype ι) (e : ι → ℕ × ℕ) (d : ι → ℝ),
    ∀ᶠ u in 𝓝[>] (0:ℝ), f u = ∑ i, d i * mono K η (e i) u

end Axis

end Strand

end Hinge

end Prism
end PMix.Fixed
