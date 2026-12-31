module

public import PCoeff.PortsEnvelope
public import PCoeff.PortsThin

/-! # A principal suffix for the complementary event -/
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

omit [MeasurableEq X] [IsFiniteMeasure μ]

namespace Ports
open Prism
variable {l h : Fin k}

open Barrier
variable {ε : ℝ}

variable (T : Deal p x z i B C ε)

include T

theorem Deal.select (hf : Solitary p) (h : 4*k*ε < spanLen C x * L p z i) :
    ∃ j ∈ C, heavy p x z i j ε ∧ (spanLen C x - alpha p x i j) * L p z i ≤ 2*k*ε ∧
      spanLen C x < 2*alpha p x i j := by
  have hk := mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) T.positive
  obtain ⟨j,hj,hh,ht⟩ := T.large hf (by linarith only [hk,h])
  exact ⟨j,hj,hh,ht,lt_of_mul_lt_mul_right
    (by linarith only [h,ht] : spanLen C x * L p z i < 2*alpha p x i j * L p z i)
    (T.room.1 i)⟩

theorem Deal.escape (ht : 0 ≤ ∑ m, z m) (hn : C ≠ []) (hf : Solitary p)
    (hu : ε = u * (height p z ⬝ᵥ x))
    (h : (x,z) ∉ Cavity.compacted p i ((1+2*(4*k+1))*u)) :
    4*k*ε < spanLen C x * L p z i := by
  by_contra! he
  refine h (T.small_envelope hf hn ht hu (by positivity) ?_)
  rw [height_roof,roof]
  linarith only [he,T.winner]

end Ports

end Riding

end Defect

end PMix.Fixed
