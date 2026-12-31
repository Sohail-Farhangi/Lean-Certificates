module

public import PCoeff.DikeCrossing

/-! # The flux to an exterior target is bounded by the width of the outlet -/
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


namespace Dike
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

open Fennel
variable {A₀ B₁ C₁ : Set ℝ}


theorem spill (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (hI : MeasurableSet I) (hi : I ⊆ A₀) (hb : I ⊆ PMix.Rauzy.base x)
    (hD : MeasurableSet D) (hd : Disjoint A₀ D)
    (hE : MeasurableSet E) (he : volume E ≠ ∞)
    (h : ∀ a ∈ A₀, p.iet x a ∈ A₀ ∨ p.iet x a ∈ E) :
    flux I (Firth.keep (p.iet x) (ret p x) I D) ≤ volume.real E := by
  let G := Firth.keep (p.iet x) (ret p x) I D
  have hG : MeasurableSet G := keep_meas (Order.measurable_iet p x) (ret_meas p x) hI hD
  have hf : MeasurableSet (I \ G) := hI.inter hG.compl
  let ν := volume.restrict (PMix.Rauzy.base x)
  have : IsFiniteMeasure ν := ⟨by
    unfold ν PMix.Rauzy.base
    rw [Measure.restrict_apply_univ]
    exact measure_Ico_lt_top⟩
  have ht := stopping (Mosaic.raw_preserves hp hx) hI hE hf sdiff_subset (c:=1) (by
    intro a ha
    unfold G at ha
    rw [Firth.lost] at ha
    obtain ⟨ha,n,hn,hu⟩ := ha
    exact ⟨n,Dike.crossing h (hi ha) (disjoint_left.mp hd.symm hn) hu⟩)
  rw [one_mul,Measure.real,Measure.real,Measure.restrict_apply hf,Measure.restrict_apply hE,
    inter_eq_left.mpr (sdiff_subset.trans hb)] at ht
  exact ht.trans (measureReal_mono inter_subset_left he)

end Dike
end Riding
end Defect
end PMix.Fixed
