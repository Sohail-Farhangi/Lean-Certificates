module

public import PCoeff.AxisRate

/-! # All but countably many slices separate every pair of monomials -/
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

def degree (η : ℝ) (l : ℕ × ℕ) := l.1*(η-1) + l.2*(-η)

def Clear (η : ℝ) := Function.Injective (degree η)

theorem clear_off (l r : ℕ × ℕ) (h : degree η l = degree η r)
    (he : l ≠ r) :
    η = ((l.1:ℝ)-r.1) / (l.1-l.2-(r.1-r.2) : ℝ) := by
  unfold degree at h
  have ht : η * (l.1-l.2-(r.1-r.2) : ℝ) = ((l.1:ℝ)-r.1) := by linarith
  have hn : (l.1-l.2-(r.1-r.2) : ℝ) ≠ 0 := by
    intro hn
    rw [hn,mul_zero] at ht
    have hh : (l.1:ℝ) = r.1 := by linarith
    have hv : (l.2:ℝ) = r.2 := by linarith
    exact he (Prod.ext (by exact_mod_cast hh) (by exact_mod_cast hv))
  exact (eq_div_iff hn).mpr ht

theorem generic : ∀ᵐ η ∂volume, Clear η := by
  let R (a : (ℕ × ℕ) × (ℕ × ℕ)) :=
    ((a.1.1:ℝ)-a.2.1) / (a.1.1-a.1.2-(a.2.1-a.2.2) : ℝ)
  apply ae_iff.mpr
  refine measure_mono_null (t:=Set.range R) ?_ ((Set.countable_range R).measure_zero volume)
  intro η hη
  change ¬ Function.Injective (degree η) at hη
  unfold Function.Injective at hη
  push Not at hη
  obtain ⟨l,r,h,he⟩ := hη
  exact ⟨(l,r),(clear_off l r h he).symm⟩

end Axis

end Strand

end Hinge

end Prism
end PMix.Fixed
