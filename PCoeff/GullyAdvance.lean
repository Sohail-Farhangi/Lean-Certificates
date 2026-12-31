module

public import PCoeff.GullyDip

/-! # Positions immediately after a wide initial letter -/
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

namespace Sea
variable {D E : Set ℝ} {A : ℝ}

open Ports Prism Prism.Hinge.Strand.Cord
variable {l h : Fin k} {B₁ B₂ : List (Fin k)}

namespace Shoal
variable {W : List (Fin k)} {c₀ : ℝ}

open Prism.Hinge.Strand.Basin.Moor.Loch.Point Cove
namespace Gully
variable {S Z : Finset (Fin k)} {τ : ℝ} {D₁ D₂ : List (Fin k)}


theorem advance (hr : W = B₁++(i::B)++[l]) (hn : W.Nodup)
    (he : B++[l] = U++j::V) (z : Fin k → ℝ) :
    position W z i + z i + spanLen U z = position W z j := by
  have ha : W = B₁++i::(B++[l]) := by simp [hr]
  have hb : W = (B₁++i::U)++j::V := by simp [ha,he]
  have h₁ : position W z i = spanLen B₁ z := by
    rw [ha] at hn ⊢
    exact position_at _ _ (fun h ↦ hn.disjoint h List.mem_cons_self)
  have h₂ : position W z j = spanLen (B₁++i::U) z := by
    rw [hb] at hn ⊢
    exact position_at _ _ (fun h ↦ hn.disjoint h List.mem_cons_self)
  rw [h₁,h₂,spanLen_append,add_assoc]
  simp [spanLen]

theorem endpoint (he : B = U++V) : ∃ j V', B++[l] = U++j::V' := by
  subst B
  cases V with
  | nil => exact ⟨l,[],by simp⟩
  | cons j V => exact ⟨j,V++[l],by simp⟩

end Gully

end Shoal


end Sea
end Riding
end Defect
end PMix.Fixed
