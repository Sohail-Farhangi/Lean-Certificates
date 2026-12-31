module

public import PCoeff.AltoCarry

/-! # Every successful trajectory meets the column on a finite grid -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed









namespace Defect
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
variable {X : Type*} [MeasurableSpace X] [MeasurableEq X] {μ : Measure X} [IsFiniteMeasure μ]
  {W : Axes μ} {k : ℕ} {p : Rows (Fin k)} {x z : Fin k → ℝ} {i j : Fin k}
  {d K M s t a b u v y : ℝ} {P : ℝ → ℝ → X}

open PMix.Fixed.Order
variable {m : Marks p} {g e : ℝ}

open scoped Matrix
variable {f : Fin k → ℝ} {hm : Measurable (Function.uncurry P)}
  {Z : Floor W p x z d P} {q : X} {r : ℝ} {w : List (Fin k)}


variable {r₀ : Rows (Fin k)} {e₀ : Arrow (Fin k)} {A : Set X} {G F : Set ℝ}
  {a₀ b₀ z₀ : Fin k → ℝ} {j₀ i₀ : Fin k} {s₀ : ℝ}

namespace Riding

open Prism.Hinge.Strand PMix.Sectors
variable {H : Motion X} {B C : List (Fin k)} {o : Fin k}

open Prism.Hinge
variable {c : ℝ} {U V : List (Fin k)}

open Absolute.Frame PMix.Window
variable {n m₁ : Fin k}


namespace Alto
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}


open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}

open PathCost Traverse.Region
variable {n₀ m₀ : ℕ} {c₀ r₁ r₂ : ℝ}

open Meter

open Patrol Matrix
variable {J : List (Arrow (Fin k))}


omit [MeasurableEq X] [IsFiniteMeasure μ] in
theorem touch {D : X → Prop} (hh : Plentiful W A s t a K) (ha : 0 < a)
    (hd : ∀ᵐ q ∂μ, D q) :
    ∀ᵐ q ∂μ, q ∉ miss W s t →
      ∃ r ∈ Icc 0 t, W.V.move r q ∈ A ∧ D (W.V.move r q) := by
  obtain ⟨N,τ,hn,hτ,rfl,h⟩ := hh
  have hd' : ∀ᵐ q ∂μ, ∀ n : ℕ, D (W.V.move ((n+1:ℝ)*τ) q) :=
    ae_all_iff.mpr fun n ↦ (W.ver _).quasiMeasurePreserving.ae hd
  filter_upwards [hd',h] with q hq hq'
  intro hm'
  by_contra hn'
  have he : ticks W A τ q N = 0 := by
    apply Finset.sum_eq_zero
    intro n hN
    have hh : (n+1:ℝ)*τ ∈ Icc 0 (N*τ) :=
      ⟨by positivity,mul_le_mul_of_nonneg_right (by exact_mod_cast
        (Finset.mem_range.mp hN : n+1 ≤ N)) hτ⟩
    exact Set.indicator_of_notMem (fun hh' ↦ hn' ⟨_,hh,hh',hq n⟩) _
  have h₀ := hq' hm'
  rw [he,mul_zero] at h₀
  exact (not_lt_of_ge h₀) (by positivity)

end Alto
end Riding
end Defect
end PMix.Fixed
