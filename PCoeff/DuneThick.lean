module

public import PCoeff.WeirBlock

/-! # A locally dense subset from a grid of intervals -/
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


def Thick (D : Set ℝ) (ε : ℝ) :=
  ∀ a ∈ D, ε ≤ 2*share D (Ico (a-ε) (a+ε))

theorem Thick.union (h : Thick D ε) (h' : Thick E ε) : Thick (D ∪ E) ε := by
  intro a ha
  have hv (S : Set ℝ) (hs : S ⊆ D ∪ E) :
      share S (Ico (a-ε) (a+ε)) ≤ share (D ∪ E) (Ico (a-ε) (a+ε)) :=
    measureReal_mono (inter_subset_inter hs Subset.rfl)
      (measure_ne_top_of_subset inter_subset_right measure_Ico_lt_top.ne)
  rcases ha with ha|ha
  · exact (h _ ha).trans (mul_le_mul_of_nonneg_left (hv D subset_union_left) zero_le_two)
  exact (h' _ ha).trans (mul_le_mul_of_nonneg_left (hv E subset_union_right) zero_le_two)

theorem sum (hG : MeasurableSet G) (he : 0 ≤ ε) (s : ℝ) :
    share G (Ico s (s+ε)) + share Gᶜ (Ico s (s+ε)) = ε := by
  have hd : Disjoint (G ∩ Ico s (s+ε)) (Gᶜ ∩ Ico s (s+ε)) :=
    disjoint_left.mpr fun _ ha hb ↦ hb.1 ha.1
  unfold share
  rw [← measureReal_union hd (hG.compl.inter measurableSet_Ico)
    (measure_ne_top_of_subset inter_subset_right measure_Ico_lt_top.ne)
    (measure_ne_top_of_subset inter_subset_right measure_Ico_lt_top.ne),
    ← union_inter_distrib_right,union_compl_self,univ_inter,Real.volume_real_Ico,
    add_sub_cancel_left,max_eq_left he]

end Dune
end Riding
end Defect
end PMix.Fixed
