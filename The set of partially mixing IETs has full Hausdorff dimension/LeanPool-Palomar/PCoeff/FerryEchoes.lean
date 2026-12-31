module

public import PCoeff.FerryAdjust
public import PCoeff.GustRelative
public import PCoeff.ChimeLane

/-! # One common good set for all bounded multiples -/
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


namespace Ferry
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


theorem moves (h : q ∉ failed W s t N) (hn : M₁ ≤ N) :
    W.V.move (M₁*t) q = W.H.move (M₁*s) q := by
  induction M₁ with
  | zero => simp [W.V.zero,W.H.zero]
  | succ m ih =>
    have he : W.H.move s (W.H.move (m*s) q) = W.V.move t (W.H.move (m*s) q) :=
      not_not.mp (fun a ↦ h (mem_iUnion₂.mpr ⟨m,Finset.mem_range.mpr hn,a⟩))
    rw [Nat.cast_succ,add_mul,add_mul,one_mul,one_mul,W.H.add,W.V.add,ih (by omega),he]

theorem echoes (Z : Floor W p x z d P) (hg : 4*|p.jump x i| ≤ x i)
    (hs : 4*(N*|s|) ≤ x i) (hu : u ∈ lane p x i)
    (hc : u ∉ Gust.lanes W P p x i s t (x i/4) N) (hn : M₁ ≤ N) :
    u+M₁*s ∈ Ico 0 (x i) ∧ Echo W P p x i (M₁*s) (M₁*t) u := by
  have hv := Gust.step_mem (Gust.central_room hg hs hu) hn
  refine ⟨hv,?_⟩
  have hf : P (L p x i+u) 0 ∉ failed W s t N := fun h ↦ hc ⟨hu,Or.inl h⟩
  unfold Echo
  rw [moves hf hn]
  exact Z.along i _ _ _ (situated hg hu) hv ⟨le_rfl,Z.pos _⟩

end Ferry
end Riding
end Defect
end PMix.Fixed
