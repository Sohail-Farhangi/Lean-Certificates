module

public import PCoeff.StraitAverage

/-! # Taking an unbounded stopping time in the count estimate -/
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

variable {ν : Measure ℝ} [IsFiniteMeasure ν]


theorem measurable_tally (hT : Measurable T) (hI : MeasurableSet I)
    (hE : MeasurableSet E) (n : ℕ) : Measurable (tally T I E n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact ((measurable_const.indicator hE).comp hT).add ((ih.indicator hI.compl).comp hT)

theorem stopping (hT : MeasurePreserving T ν ν) (hI : MeasurableSet I)
    (hE : MeasurableSet E) (hG : MeasurableSet G) (hg : G ⊆ I)
    (h : ∀ a ∈ G, ∃ n, c ≤ tally T I E n a) :
    c * ν.real G ≤ ν.real E := by
  let S : ℕ → Set ℝ := fun n ↦ G ∩ {a | c ≤ tally T I E n a}
  have hs : Monotone S :=
    fun _ _ hij a ha ↦ ⟨ha.1,ha.2.trans (taller T I E a hij)⟩
  have he : ⋃ n, S n = G := by
    refine subset_antisymm (iUnion_subset fun _ ↦ inter_subset_left) fun a ha ↦ ?_
    obtain ⟨n,hn⟩ := h a ha
    exact mem_iUnion.mpr ⟨n,ha,hn⟩
  have ht : Tendsto (fun n ↦ ν.real (S n)) atTop (𝓝 (ν.real G)) := by
    rw [← he]
    exact (ENNReal.tendsto_toReal (measure_ne_top ν _)).comp (tendsto_measure_iUnion_atTop hs)
  apply le_of_tendsto' (ht.const_mul c)
  intro n
  have hm : MeasurableSet (S n) := hG.inter
    (measurableSet_le measurable_const (measurable_tally hT.measurable hI hE n))
  have hi := tally_int hT hI hE n
  refine (setIntegral_ge_of_const_le_real hm (measure_ne_top ν _) (f:=tally T I E n)
    (fun a ha ↦ ha.2) hi.integrableOn).trans (le_trans ?_ (average hT hI hE n))
  exact setIntegral_mono_set hi.integrableOn (Eventually.of_forall (tally_nn T I E n))
    (Eventually.of_forall (fun _ ha ↦ hg ha.1))

end Strait
end Riding
end Defect
end PMix.Fixed
