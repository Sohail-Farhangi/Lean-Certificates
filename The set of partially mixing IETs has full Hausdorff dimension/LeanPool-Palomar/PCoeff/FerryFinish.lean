module

public import PCoeff.FerryProject
public import PCoeff.ChimeUnique

/-! # Rigid arrival and departure when one counter agrees -/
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


namespace Ferry
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [MeasurableEq X] [IsFiniteMeasure μ]

open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}

open PathCost Traverse.Region
variable {n₀ m₀ : ℕ} {c₀ r₁ r₂ : ℝ}

open Meter

open Patrol Matrix
variable {J : List (Arrow (Fin k))}

open Glen

variable {q₁ q₂ q₃ q₄ : X} {γ : Bool} {d₀ : ℝ}

variable {j₁ j₂ : ℤ} {s₂ t₁ t₂ : ℝ}

open Traverse.Bank Chime


theorem finish (Z : Floor W p x z d P) (hx : Independent x) (hg : 4*|p.jump x l| ≤ x l)
    (hf : Facing β (L p x l) (R p x l))
    (ha : u ∈ lane p x l) (hb : v ∈ lane p x l)
    (hu : Ledger P p x z l β q (P (L p x l+u) 0) c)
    (hv : Ledger P p x z l β q (P (L p x l+v) 0) c)
    (hu' : W.V.move t q = P (L p x l+u) 0) (hv' : W.V.move r q = P (L p x l+v) 0) :
    u = v ∧ t = r := by
  have ha' := situated hg ha
  have hb' := situated hg hb
  have h₀ := (hu.flip.join Z hv).read Z (base Z ha') (base Z hb')
  rw [neg_add_cancel] at h₀
  have h₁ : Run W P p x l β u v (r-t) 0 :=
    ⟨by rw [← hu',← W.V.add,add_sub_cancel,hv'],h₀⟩
  have h₂ : Run W P p x l β u u 0 0 := ⟨by rw [W.V.zero],by rw [sub_self]; exact Count.zero⟩
  have hh := Run.unique Z hx (by linarith only [hg,abs_nonneg (p.jump x l)]) hf
    ha' hb' ha hb h₂ h₁
  exact ⟨hh.1,by linarith only [hh.2]⟩

end Ferry
end Riding
end Defect
end PMix.Fixed
