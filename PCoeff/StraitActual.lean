module

public import PCoeff.StraitSetting
public import PCoeff.FirthActual

/-! # Cutting at any measurable subset of a strip -/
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

def transportedSet (p : Rows (Fin k)) (x : Fin k → ℝ) (I : Set ℝ) (D : Set ℝ) :=
  (I ∩ (ret p x ⁻¹' keep (p.iet x) (ret p x) I D)) ∪ ((I)ᶜ ∩ keep (p.iet x) (ret p x) I D)

theorem screen (hp : p.Valid) (hx : ∀ i, 0 < x i) (hg : 4*|p.jump x l| ≤ x l)
    (hI : MeasurableSet I) (hi : I ⊆ strip p x l) (hD : MeasurableSet D) :
    Screen p x l I (keep (p.iet x) (ret p x) I D) (transportedSet p x I D) := by
  have hG : MeasurableSet (keep (p.iet x) (ret p x) I D) :=
    keep_meas (Order.measurable_iet p x) (ret_meas p x) hI hD
  have eq : ∀ t ∉ I, t ∈ keep (p.iet x) (ret p x) I D ↔ t ∈ transportedSet p x I D := by
    intro t ht
    simp [transportedSet,ht]
  refine ⟨⟨hp,hx,hg,hG,(hI.inter (hG.preimage (ret_meas p x))).union (hI.compl.inter hG),?_,fun _ ht ↦ eq _ (mt (fun h ↦ hi h) ht)⟩,hi,eq⟩
  · intro i u hu
    obtain ⟨he,he'⟩ := returned hp hx hu
    by_cases h : R p x i+u ∈ I
    · simp only [transportedSet,mem_union,mem_inter_iff,mem_preimage,h,he',mem_compl_iff,
        not_true_eq_false,false_and,true_and,or_false]
    simpa [transportedSet,h] using keep_step (D:=D) he he' h



end Strait
end Riding
end Defect
end PMix.Fixed
