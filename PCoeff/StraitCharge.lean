module

public import PCoeff.StraitStopping
public import PCoeff.StraitActual
public import PCoeff.FirthIdentity

/-! # Transferring the stopped count to unnormalized width -/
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


theorem charge (hd : Screen p x l I G S) (hI : MeasurableSet I)
    (h : ∀ a ∈ I \ G, ∃ n, c ≤ tally (p.iet x) I (strip p x l \ I) n a) :
    c * flux I G ≤ volume.real (strip p x l \ I) := by
  let ν := volume.restrict (PMix.Rauzy.base x)
  have : IsFiniteMeasure ν := ⟨by
    unfold ν PMix.Rauzy.base
    rw [Measure.restrict_apply_univ]
    exact measure_Ico_lt_top⟩
  have hA : strip p x l ⊆ PMix.Rauzy.base x := by
    intro a ha
    have hh : a-L p x l ∈ lane p x l :=
      ⟨by linarith only [ha.1],by linarith only [ha.2]⟩
    have ht := piece_subset_base hd.cut.valid.1 (fun i ↦ (hd.cut.valid.2.2 i).1) hd.cut.pos l
      (cell_piece (situated hd.cut.broad hh))
    rwa [add_sub_cancel] at ht
  have hf : MeasurableSet (I \ G) := hI.inter hd.cut.source.compl
  have he : MeasurableSet (strip p x l \ I) := measurableSet_Ico.inter hI.compl
  have ha := stopping (Mosaic.raw_preserves hd.cut.valid hd.cut.pos) hI he hf sdiff_subset h
  rw [Measure.real,Measure.real,Measure.restrict_apply hf,Measure.restrict_apply he,
    inter_eq_left.mpr (sdiff_subset.trans (hd.sub.trans hA)),
    inter_eq_left.mpr (sdiff_subset.trans hA)] at ha
  exact ha

end Strait
end Riding
end Defect
end PMix.Fixed
