module

public import PCoeff.FirthKeep
public import PCoeff.FirthReturn

/-! # The actual switch set realizes the weighted cut -/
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


namespace Firth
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


def source (p : Rows (Fin k)) (x : Fin k → ℝ) (l : Fin k) (D : Set ℝ) :=
  keep (p.iet x) (ret p x) (strip p x l) D

def carried (p : Rows (Fin k)) (x : Fin k → ℝ) (l : Fin k) (D : Set ℝ) :=
  (strip p x l ∩ (ret p x ⁻¹' source p x l D)) ∪ ((strip p x l)ᶜ ∩ source p x l D)

def switches (p : Rows (Fin k)) (x : Fin k → ℝ) (l : Fin k) (D : Set ℝ) :=
  strip p x l ∩ seek (p.iet x) (p.iet x ⁻¹' strip p x l) D

theorem actual (hp : p.Valid) (hx : ∀ i, 0 < x i) (hg : 4*|p.jump x l| ≤ x l)
    (hD : MeasurableSet D) :
    Cut p x l (source p x l D) (carried p x l D) := by
  have hI : MeasurableSet (strip p x l) := measurableSet_Ico
  have hG : MeasurableSet (source p x l D) :=
    keep_meas (Order.measurable_iet p x) (ret_meas p x) hI hD
  refine ⟨hp,hx,hg,hG,(hI.inter (hG.preimage (ret_meas p x))).union (hI.compl.inter hG),?_,?_⟩
  · intro i u hu
    obtain ⟨he,he'⟩ := returned hp hx hu
    by_cases h : R p x i+u ∈ strip p x l
    · simp only [carried,mem_union,mem_inter_iff,mem_preimage,h,he',mem_compl_iff,
        not_true_eq_false,false_and,true_and,or_false]
    simpa [carried,h,source] using keep_step (D:=D) he he' h
  intro t ht
  simp [carried,ht]

theorem loss_eq : loss p x l (source p x l D) = volume.real (switches p x l D) := by
  rw [loss,source,lost,switches]

theorem measurable_switches (hD : MeasurableSet D) (p : Rows (Fin k)) (x : Fin k → ℝ)
    (l : Fin k) : MeasurableSet (switches p x l D) := by
  have hI : MeasurableSet (strip p x l) := measurableSet_Ico
  have h := Order.measurable_iet p x
  exact hI.inter (seek_meas h (hI.preimage h) hD)

end Firth
end Riding
end Defect
end PMix.Fixed
