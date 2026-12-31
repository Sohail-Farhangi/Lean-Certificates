module

public import PCoeff.DuneCell

/-! # A uniform grid of locally dense cells -/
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


theorem grid (hG : MeasurableSet G) (he : 0 ≤ ε) (s : ℝ) (N : ℕ) :
    ∃ D, MeasurableSet D ∧ D ⊆ G ∩ Ico s (s+N*ε) ∧ Thick D ε ∧
      N*ε ≤ volume.real D + 2*share Gᶜ (Ico s (s+N*ε)) := by
  induction N with
  | zero =>
    exact ⟨∅,MeasurableSet.empty,empty_subset _,by simp [Thick],by simp [share]⟩
  | succ n ih =>
    obtain ⟨D,hd,hs,ht,hw⟩ := ih
    obtain ⟨E,hE,hs',ht',hw'⟩ := Dune.cell hG he (s+n*ε)
    have h₀ : Disjoint D E := disjoint_left.mpr fun _ ha hb ↦ (hs ha).2.2.not_ge (hs' hb).2.1
    rw [Nat.cast_succ,add_mul,one_mul]
    refine ⟨_,hd.union hE,?_,ht.union ht',?_⟩
    · intro a ha
      rcases ha with h|h
      · exact ⟨(hs h).1,(hs h).2.1,by linarith only [(hs h).2.2,he]⟩
      exact ⟨(hs' h).1,by linarith only [(hs' h).2.1,show 0 ≤ (n:ℝ)*ε by positivity],
        by linarith only [(hs' h).2.2]⟩
    rw [measureReal_union h₀ hE (measure_ne_top_of_subset (hs.trans inter_subset_right)
      measure_Ico_lt_top.ne) (measure_ne_top_of_subset (hs'.trans inter_subset_right)
      measure_Ico_lt_top.ne),Ria.split hG.compl (by positivity) he]
    linarith only [hw,hw']

end Dune
end Riding
end Defect
end PMix.Fixed
