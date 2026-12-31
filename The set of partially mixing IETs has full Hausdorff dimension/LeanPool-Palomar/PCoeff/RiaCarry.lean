module

public import PCoeff.StraitCharge
public import PCoeff.AltoReady

/-! # Carrying an invariant set to every induced base -/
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


namespace Ria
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


theorem iterate (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (hc : Carried p x G G) (ha : a ∈ PMix.Rauzy.base x) (n : ℕ) :
    a ∈ G ↔ (p.iet x)^[n] a ∈ G := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply,← ih (hp.iet_mapsTo hx ha)]
    obtain ⟨i,hi⟩ := hp.top_cover ha
    have hu : a-L p x i ∈ Ico 0 (x i) :=
      ⟨sub_nonneg.mpr hi.1,by linarith only [hi.2]⟩
    have h := hc i _ hu
    have he := hp.iet_offset hx i hu
    rw [add_sub_cancel] at he h
    rwa [he]

theorem carry (h : Walk p J r₀) (hp : p.Valid) (hw : Widths J x a₀) (hc : Carried p x G G) :
    Carried r₀ a₀ G G := by
  induction h generalizing x with
  | nil => obtain rfl := hw.2; exact hc
  | @cons p q r e v h h' ih =>
    obtain ⟨y,hu,hw⟩ := hw
    apply ih (h.valid hp) hw
    intro i u hi
    have hy := hw.positive
    have ha := piece_subset_base (h.valid hp).1 (fun m ↦ ((h.valid hp).2.2 m).1) hy i (cell_piece hi)
    obtain ⟨n,_,_,he,_,_⟩ := h.first_return hp hu ha
    have ha' : L q y i+u ∈ PMix.Rauzy.base x := by
      exact ⟨ha.1,ha.2.trans_le (Finset.sum_le_sum
        (fun m _ ↦ Edge.width_mono (l:=[e]) (x:=x) (y:=y) ⟨y,hu,hy,rfl⟩ m))⟩
    rw [(h.valid hp).iet_offset hy i hi] at he
    rw [← he]
    exact iterate hp hu.1 hc ha' n

end Ria
end Riding
end Defect
end PMix.Fixed
