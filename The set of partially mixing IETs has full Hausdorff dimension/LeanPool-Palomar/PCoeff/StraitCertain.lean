module

public import PCoeff.StraitScreen

/-! # A whole turn in the later label incurs no error -/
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


theorem earlier_neq (Z : Floor W p x z d P) (h : Walk p J r₀)
    (hw : Widths J x a₀) (hl : l ∉ itinerary J j)
    (ha : Place P p x z q i u) (hb : Place P r₀ a₀ (undo J z) q j v) : i ≠ l := by
  obtain ⟨o,b,ho,ho'⟩ := Ferry.earlier Z h hw hl hb
  rwa [(ha.equal ho Z).1]

theorem Screen.certain (hd : Screen p x l I G S) (Z : Floor W p x z d P)
    (h : Walk p J r₀) (hw : Widths J x a₀) (Z₁ : Floor W r₀ a₀ (undo J z) d₀ P)
    (hx : Independent x) (hf : Facing β (L p x l) (R p x l))
    (hl : l ∉ itinerary J j)
    (hu : u ∈ Ico 0 (a₀ j)) (hv : v ∈ Ico 0 (a₀ j)) (hr : 0 ≤ r)
    (hc : Link W P p x z l β r₀ a₀ (undo J z) j γ
      (P (L r₀ a₀ j+u) 0) (P (L r₀ a₀ j+v) 0) r 0 0) :
    Lifted x (sizes p x G) (v-u) (lengthTo G (L r₀ a₀ j+v)-lengthTo G (L r₀ a₀ j+u)) := by
  obtain ⟨i,b,ha⟩ := common_base Z h hw Z₁ j
  obtain ⟨hm,he⟩ := ha _ hu
  obtain ⟨hm',he'⟩ := ha _ hv
  have h₀ := Ferry.base Z hm
  have hi := earlier_neq Z h hw hl h₀ (he ▸ Ferry.base Z₁ hu)
  rw [he,he'] at hc ⊢
  obtain ⟨a,h',h₁⟩ := hd.trace Z hx hf hm hm' hr hc.1 hc.2.1
  simp only [waiting,hi,false_and,ite_false,add_zero,sub_zero,zero_mul,abs_nonpos_iff] at h₁
  rw [sub_eq_zero.mp h₁]
  rwa [show L p x i+(v+b)-(L p x i+(u+b)) = v-u by ring] at h'

end Strait
end Riding
end Defect
end PMix.Fixed
