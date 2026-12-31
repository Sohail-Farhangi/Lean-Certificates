module

public import PCoeff.RiaAvoid
public import PCoeff.StraitSpan

/-! # The restricted jump reads the recurrent part of the strip -/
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


namespace Ria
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

open Prism.Hinge.Strand.Gate.Bay
variable {a₁ a₂ δ : ℝ} {j₃ j₄ : ℤ}

open Ferry
variable {a₃ a₄ : ℝ} {n₁ n₂ n₃ : ℕ}

variable {S D I B₀ : Set ℝ} {L₀ : List (Fin k)}

variable {T Y : ℝ → ℝ}

open Firth
variable {E : Set ℝ} {s₃ c₃ a₅ : ℝ}

open Strait Alto Prism.Shape Return Thread Mosaic
variable {r₁ : Rows (Fin k)} {M₃ : List (Arrow (Fin k))}


theorem read (hp : p.Valid) (hx : ∀ i, 0 < x i) (hg : 4*|p.jump x l| ≤ x l)
    (hG : MeasurableSet G) (hc : Carried p x G G) :
    |p.jump (sizes p x G) l| = share G (strip p x l) := by
  obtain ⟨u,hu,v,_,he,h⟩ := turn_span hx hg hG
  have he' : L p x l+v = R p x l+u := by
    unfold L R
    unfold Rows.jump at he
    linarith only [he]
  rwa [he',hc.shift hp hx hG hG ⟨hu.1,hu.2.le⟩,add_sub_cancel_left] at h

theorem not_seen (hp : p.Valid) (hx : ∀ i, 0 < x i) (hg : 4*|p.jump x l| ≤ x l)
    (hD : MeasurableSet D) (ha : ∀ a ∈ I, ∀ n : ℕ, (p.iet x)^[n] a ∉ D) :
    |p.jump (sizes p x (returning (p.iet x) D)) l| ≤ volume.real (strip p x l \ I) := by
  rw [read hp hx hg (returning_meas (Order.measurable_iet p x) hD) (carries hp hx D)]
  exact measureReal_mono (fun _ h ↦ ⟨h.2,disjoint_left.mp (avoided ha) h.1⟩)
    (measure_ne_top_of_subset sdiff_subset measure_Ico_lt_top.ne)

end Ria
end Riding
end Defect
end PMix.Fixed
