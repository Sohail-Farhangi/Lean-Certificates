module

public import PCoeff.WeirTurns
public import PCoeff.WeirMute

/-! # A collision on the broad target forces equality -/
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


namespace Weir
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


theorem collision (Z : Floor W p x z d P) (hx : Independent x)
    (hf : Bower.FreePair |a| |p.jump x l|) (ha : 0 < |a|) (hb : 0 < |p.jump x l|)
    (hm : Mute x l a) (hu : u ∈ Ico 0 (x l)) (hv : v ∈ Ico 0 (x l))
    (he : v-u = j₁*a)
    (h₁ : W.V.move r q = P (L p x l+u) 0) (h₂ : W.V.move t q = P (L p x l+v) 0) :
    u = v := by
  have h₀ : Mute x l (v-u) := by rw [he]; exact scale_mute hm j₁
  rcases le_total r t with h|h
  · have hh : W.V.move (t-r) (P (L p x l+u) 0) = P (L p x l+v) 0 := by
      rw [← h₁,← W.V.add,add_sub_cancel,h₂]
    obtain ⟨n,hn⟩ := turns Z hx h₀ hu hv (sub_nonneg.mpr h) hh
    exact incompatible hf ha hb he hn
  have hh : W.V.move (r-t) (P (L p x l+v) 0) = P (L p x l+u) 0 := by
    rw [← h₂,← W.V.add,add_sub_cancel,h₁]
  have he' : u-v = (↑(-j₁):ℝ)*a := by rw [Int.cast_neg,neg_mul,← he,neg_sub]
  obtain ⟨n,hn⟩ := turns Z hx (show Mute x l (u-v) by rw [← neg_sub]; exact h₀.neg)
    hv hu (sub_nonneg.mpr h) hh
  exact (incompatible hf ha hb he' hn).symm

end Weir
end Riding
end Defect
end PMix.Fixed
