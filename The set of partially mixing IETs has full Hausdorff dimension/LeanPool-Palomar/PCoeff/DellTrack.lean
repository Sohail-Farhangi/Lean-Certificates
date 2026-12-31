module

public import PCoeff.DellStep

/-! # Tracking suffix visits and weighted displacements along any orbit -/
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


namespace Dell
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


def visits (T : ℝ → ℝ) (E : Set ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n+1, a => E.indicator (fun _ ↦ (1:ℝ)) (T a) + visits T E n (T a)

theorem Sieve.track (h : Sieve p x l I G S) (ha : a ∈ PMix.Rauzy.base x) (n : ℕ) :
    ∃ f, Grid f ∧ x ⬝ᵥ f = (p.iet x)^[n] a - a ∧
      f l = visits (p.iet x) (Dell.rim p x l) n a ∧
      |lengthTo G ((p.iet x)^[n] a)-lengthTo G a-sizes p x G ⬝ᵥ f| ≤ f l * flux I G := by
  induction n generalizing a with
  | zero => exact ⟨0,⟨0,by ext; simp [integerRow]⟩,by simp,rfl,by simp⟩
  | succ n ih =>
    obtain ⟨f,hf,hx,hl,hb⟩ := ih (h.valid.iet_mapsTo h.pos ha)
    obtain ⟨i,hi⟩ := h.valid.top_cover ha
    have hu : a-L p x i ∈ Ico 0 (x i) := ⟨sub_nonneg.mpr hi.1,by linarith only [hi.2]⟩
    have he := h.valid.iet_offset h.pos i hu
    rw [add_sub_cancel] at he
    have hs := h.step hu
    rw [add_sub_cancel,← he] at hs
    have hg : Grid (letter p i + f) := by
      have hz : Grid (0 : Fin k → ℝ) := ⟨0,by ext; simp [integerRow]⟩
      simpa using (letter_grid p i).sub (hz.sub hf)
    refine ⟨letter p i+f,hg,?_,?_,?_⟩
    · rw [Function.iterate_succ_apply,dotProduct_add,hx,letter_value]
      have he' : p.iet x a = p.jump x i + a := by rw [he]; unfold L Rows.jump; ring
      linarith only [he']
    · rw [visits,Pi.add_apply,hl,Dell.land h.valid h.pos h.last hu,← he]
    rw [Function.iterate_succ_apply,dotProduct_add,letter_value,Pi.add_apply,add_mul]
    rw [abs_le] at hb hs ⊢
    constructor <;> linarith only [hb.1,hb.2,hs.1,hs.2]

end Dell
end Riding
end Defect
end PMix.Fixed
