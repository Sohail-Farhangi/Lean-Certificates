module

public import PCoeff.AxisKey

/-! # Scaling the vertical row of a horizontal passage -/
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

open Defect.Riding.Barrier

theorem advance_mul (ht : 0 < t) :
    Next p (t • z) i j (t*s) ↔ Next p z i j s := by
  simp only [Next,Pi.smul_apply,smul_eq_mul,← mul_sub,mul_nonneg_iff_of_pos_left ht,
    show t * (s-z i) < 0 ↔ s-z i < 0 by rw [← not_le,← not_le (a:=0) (b:=s-z i),mul_nonneg_iff_of_pos_left ht]]

theorem sail_mul (ht : 0 < t) (W : List (Fin k)) :
    Sail p (t • z) i (t*s) W j ↔ Sail p z i s W j := by
  induction W generalizing i s with
  | nil =>
    constructor <;> intro h <;> cases h <;> constructor
  | cons n W ih =>
    constructor
    · intro h
      cases h with
      | step hn hs =>
        rw [Pi.smul_apply,smul_eq_mul,← mul_sub] at hs
        exact Sail.step ((advance_mul ht).mp hn) (ih.mp hs)
    intro h
    cases h with
    | step hn hs =>
      refine Sail.step ((advance_mul ht).mpr hn) ?_
      rw [Pi.smul_apply,smul_eq_mul,← mul_sub]
      exact ih.mpr hs

end Axis

end Strand

end Hinge

end Prism
end PMix.Fixed
