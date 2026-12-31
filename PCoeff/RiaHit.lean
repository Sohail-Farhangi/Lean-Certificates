module

public import PCoeff.RiaLower
public import PCoeff.RiaRead

/-! # A large part of a terminal strip reaches any half of a later interval -/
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


theorem continued.hit (hd : continued r₀ a₀ b)
    (h : Walk p J r₀) (hp : p.Valid) (hw : Widths J x a₀)
    (hf : facing p l U) (hg : 4*|p.jump x l| ≤ x l)
    (hi : 2*b*b*volume.real (strip p x l \ I) < |p.jump x l|)
    (hD : MeasurableSet D) (h₁ : D ⊆ piece r₀.top a₀ j)
    (h₂ : a₀ j ≤ 2*volume.real D) :
    ∃ a ∈ I, ∃ n : ℕ, (p.iet x)^[n] a ∈ D := by
  by_contra! h₀
  have hr := h.valid hp
  have hy := (h.width_iff.mp hw).1
  have ha := piece_subset_base hr.1 (fun i ↦ (hr.2.2 i).1) hy j
  have hs : PMix.Rauzy.base a₀ ⊆ PMix.Rauzy.base x := Ico_subset_Ico_right
    (Finset.sum_le_sum (fun i _ ↦ Edge.width_mono hw i))
  let G := returning (p.iet x) D
  have hv : volume.real D ≤ sizes r₀ a₀ G j := by
    rw [← full_return hp hw.positive hD (h₁.trans (ha.trans hs))]
    exact measureReal_mono (inter_subset_inter Subset.rfl h₁)
      (measure_ne_top_of_subset inter_subset_right measure_Ico_lt_top.ne)
  have hb := hd.lower h hp hw (returning_meas (Order.measurable_iet p x) hD)
    (carries hp hw.positive D) (h₂.trans (mul_le_mul_of_nonneg_left hv (by norm_num))) hf
  exact hi.not_ge (hb.trans (mul_le_mul_of_nonneg_left (not_seen hp hw.positive hg hD h₀)
    (by nlinarith only [sq_nonneg b])))

end Ria
end Riding
end Defect
end PMix.Fixed
