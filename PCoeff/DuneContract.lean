module

public import PCoeff.DuneThick

/-! # A dense target forces contraction of the surviving length -/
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


namespace Dune
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [IsFiniteMeasure μ]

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

open Ria Fjord

open Weir
variable {ε : ℝ}


theorem Thick.contract (ht : Thick D ε) (_hm : MeasurableSet D)
    (ha : a ∈ D) (he : 0 ≤ ε) (he' : 0 ≤ a-ε)
    (hG : MeasurableSet G) (hd : Disjoint G D) :
    2*|lengthTo G (a+ε)-lengthTo G (a-ε)| ≤ 3*ε := by
  have hb : a-ε ≤ a+ε := by linarith only [he]
  rw [Firth.interval hG he' hb,add_sub_cancel_left,
    abs_of_nonneg (show 0 ≤ share G (Ico (a-ε) (a+ε)) from measureReal_nonneg)]
  have h₀ := Dune.sum hG (show 0 ≤ 2*ε by positivity) (a-ε)
  rw [show a-ε+2*ε = a+ε by ring] at h₀
  have h₁ : share D (Ico (a-ε) (a+ε)) ≤ share Gᶜ (Ico (a-ε) (a+ε)) :=
    measureReal_mono (inter_subset_inter (fun _ h h' ↦ disjoint_left.mp hd h' h) Subset.rfl)
      (measure_ne_top_of_subset inter_subset_right measure_Ico_lt_top.ne)
  linarith only [ht _ ha,h₀,h₁]

theorem Thick.bound (ht : Thick D |s|) (hm : MeasurableSet D)
    (ha : a ∈ D) (he : 0 ≤ a-|s|)
    (hG : MeasurableSet G) (hd : Disjoint G D) :
    2*|lengthTo G (a+s)-lengthTo G (a+-s)| ≤ 3*|s| := by
  have hh := ht.contract hm ha (abs_nonneg _) he hG hd
  rcases le_total 0 s with hs|hs
  · rw [abs_of_nonneg hs,sub_eq_add_neg] at hh
    rwa [abs_of_nonneg hs]
  rw [abs_of_nonpos hs,sub_neg_eq_add,abs_sub_comm] at hh
  rwa [abs_of_nonpos hs]

end Dune
end Riding
end Defect
end PMix.Fixed
