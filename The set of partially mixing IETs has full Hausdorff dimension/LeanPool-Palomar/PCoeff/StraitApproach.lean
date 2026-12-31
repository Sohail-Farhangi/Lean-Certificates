module

public import PCoeff.StraitRoll
public import PCoeff.StraitFrequent

/-! # At least three quarters of orbits reach a good base point -/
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


namespace Strait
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


theorem approach [StandardBorelSpace X] [IsProbabilityMeasure μ]
    (Z : Floor W p x z d P) (hd : 0 < d) (hc : Calibrated Z hm K) (hk : 0 < K)
    (hr : Alto.Ready p x z f s e K l) (hs : x ⬝ᵥ height p f = s) (ht : 0 < t)
    (hE : error W s t ≤ e) (hu : e ≤ 1/40) (hn : 4*(N*|s|) ≤ x l)
    (hL : 7680*K*N*e ≤ x l*height p z l) :
    ∃ E : Set X, MeasurableSet E ∧ μ.real E ≤ 1/4 ∧ ∀ᵐ q ∂μ, q ∉ E →
      ∃ a ∈ Icc (-20*t) (20*t), ∃ u ∈ clear W P p x l s t N,
        W.V.move a q = P (L p x l+u) 0 := by
  obtain ⟨hB,hh⟩ := Alto.Ready.use Z hd hc hk hr hs ht hE (by linarith only [hu])
  have h₀ := dimmed_price Z hc hk.le hr.gap hr.pos hn hE
  have h₁ := Alto.repeat_cost W s t 5
  norm_num at h₁
  have h₂ := Meter.inside_meas Z hm (dimmed_meas (hm:=hm) W p x l s t N) inter_subset_left
  obtain ⟨E,h₃,h₄,h₅⟩ := frequent hh hk (mul_pos (Z.widths l) (Z.high l)) h₂
    (by linarith only [hL,h₀]) (by linarith only [h₁,hE,hu])
  have ha := Meter.area (l:=l) hc measurableSet_Ico Subset.rfl
  rw [Real.volume_real_Ico,sub_zero,max_eq_left (Z.widths l).le] at ha
  have hA : x l*height p z l ≤ K := by
    rw [← ha]
    exact mul_le_of_le_one_right hk.le
      ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
  refine ⟨E,h₃,h₄,?_⟩
  filter_upwards [h₅] with q hq
  intro hq'
  obtain ⟨r,ha,hb⟩ := hq hq'
  exact roll_base Z hr.pos hr.gap ht hA hB ha hb

end Strait
end Riding
end Defect
end PMix.Fixed
