module

public import PCoeff.FennelPrepared

/-! # Recovering local high density on one of two copies -/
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


namespace Fennel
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

open Ria Fjord

open Weir
variable {ε : ℝ}

open Dell Dune


theorem Setting.access (h : Fennel.Setting p x l |s|) (Z : Floor W p x z d P)
    (hi : I = selected W P p x l s t)
    (hd : Sieve p x l I G S)
    (hh : 16*volume.real (Dell.rim p x l \ I) < |s|)
    (hf : 16*flux I G ≤ |s|) (ha : a ∈ I) :
    PreparedAt W P x s t G a ∨ PreparedAt W P x s t G (p.iet x a) := by
  have he : 4*volume.real (band p x l |s| \ G) ≤ |s| := by
    have hs : Dell.rim p x l \ G ⊆ (Dell.rim p x l \ I) ∪ (I \ G) := by
      intro v hv
      by_cases ht : v ∈ I
      · exact Or.inr ⟨ht,hv.2⟩
      exact Or.inl ⟨hv.1,ht⟩
    have h₀ : volume (Dell.rim p x l) ≠ ∞ := measure_Ico_lt_top.ne
    have h₁ : volume (Dell.rim p x l \ I) ≠ ∞ := measure_ne_top_of_subset sdiff_subset h₀
    have h₂ : volume (I \ G) ≠ ∞ := measure_ne_top_of_subset (sdiff_subset.trans hd.sub) h₀
    have h₃ := (measureReal_mono hs (measure_union_lt_top h₁.lt_top h₂.lt_top).ne).trans
      (measureReal_union_le ..)
    unfold Strait.flux at hf
    linarith only [hh,hf,h.loss hd,h₃]
  rw [hi] at ha
  rcases h.copies ha.1 with h₀|h₀
  · exact Or.inl (prepared Z h₀ (fun hh ↦ ha.2 (Or.inl hh)) hd.source he)
  refine Or.inr (prepared Z h₀ ?_ hd.source he)
  rw [h.shift (h.crop ha.1),sub_eq_add_neg]
  exact fun hh ↦ ha.2 (Or.inr hh)

end Fennel
end Riding
end Defect
end PMix.Fixed
