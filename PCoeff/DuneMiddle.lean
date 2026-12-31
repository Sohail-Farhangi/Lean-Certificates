module

public import PCoeff.DuneGrid

/-! # A thick subset occupying at least half of a broad interval -/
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


def middle (s b ε : ℝ) := Ico (s+2*ε) (s+b-2*ε)

theorem thick_middle (hG : MeasurableSet G) (he : 0 < ε) (hb : 16*ε ≤ b)
    (hh : 16*share Gᶜ (middle s b ε) ≤ b) :
    ∃ D, MeasurableSet D ∧ D ⊆ G ∩ middle s b ε ∧ Thick D ε ∧ b ≤ 2*volume.real D := by
  let n := ⌊(b-4*ε)/ε⌋₊
  have hn : (n:ℝ)*ε ≤ b-4*ε :=
    (le_div_iff₀ he).mp (Nat.floor_le (div_nonneg (by linarith only [hb,he]) he.le))
  have hn' : b-4*ε < (n+1:ℝ)*ε := (div_lt_iff₀ he).mp (Nat.lt_floor_add_one _)
  have hs : Ico (s+2*ε) (s+2*ε+n*ε) ⊆ middle s b ε :=
    Ico_subset_Ico_right (by linarith only [hn])
  obtain ⟨D,hd,hg,ht,hw⟩ := grid hG he.le (s+2*ε) n
  refine ⟨D,hd,hg.trans (inter_subset_inter Subset.rfl hs),ht,?_⟩
  have h : share Gᶜ (Ico (s+2*ε) (s+2*ε+n*ε)) ≤ share Gᶜ (middle s b ε) :=
    measureReal_mono (inter_subset_inter Subset.rfl hs)
      (measure_ne_top_of_subset inter_subset_right measure_Ico_lt_top.ne)
  linarith only [h,hh,hw,hn',hb,he]

end Dune
end Riding
end Defect
end PMix.Fixed
