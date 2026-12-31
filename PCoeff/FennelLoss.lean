module

public import PCoeff.FennelCopies

/-! # The two overlapping copies lose at most twice the rejected length -/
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


theorem copied (h : ∀ a ∈ E, a ∈ D ∨ a+g ∈ D) (hm : MeasurableSet D)
    (hf : volume D ≠ ∞) : volume.real E ≤ 2*volume.real D := by
  have hs : E ⊆ D ∪ ((· + g) ⁻¹' D) := fun a ha ↦ h a ha
  have hh := measurePreserving_add_right volume g
  have ht : volume ((· + g) ⁻¹' D) ≠ ∞ := by rwa [hh.measure_preimage hm.nullMeasurableSet]
  have hu := (measureReal_mono hs (measure_union_lt_top hf.lt_top ht.lt_top).ne).trans
    (measureReal_union_le ..)
  rwa [hh.measureReal_preimage hm.nullMeasurableSet,← two_mul] at hu

theorem moves (h : Sieve p x l I G S) (ha : a ∈ PMix.Rauzy.base x) :
    a ∈ G ↔ p.iet x a ∈ S := by
  obtain ⟨i,hi⟩ := h.valid.top_cover ha
  have hu : a-L p x i ∈ Ico 0 (x i) := ⟨sub_nonneg.mpr hi.1,by linarith only [hi.2]⟩
  have hh := h.move i _ hu
  have he := h.valid.iet_offset h.pos i hu
  rw [add_sub_cancel] at he hh
  rwa [he]

theorem Setting.loss (h : Fennel.Setting p x l d) (hd : Sieve p x l I G S) :
    volume.real (band p x l d \ G) ≤ 2*volume.real (Dell.rim p x l \ G) := by
  apply copied (g:=|p.jump x l|) _ (measurableSet_Ico.inter hd.source.compl)
    (measure_ne_top_of_subset sdiff_subset measure_Ico_lt_top.ne)
  intro a ha
  by_cases hh : a ∈ Dell.rim p x l
  · exact Or.inl ⟨hh,ha.2⟩
  obtain ⟨hb,he⟩ := h.back ha.1 hh
  have hc : a+|p.jump x l| ∈ PMix.Rauzy.base x :=
    piece_subset_base h.valid.1 (fun i ↦ (h.valid.2.2 i).1) h.pos l (h.whole (h.crop hb))
  refine Or.inr ⟨hb,?_⟩
  rw [mem_compl_iff,moves hd hc,he,← hd.agree a (fun ht ↦ hh (hd.sub ht))]
  exact ha.2

end Fennel
end Riding
end Defect
end PMix.Fixed
