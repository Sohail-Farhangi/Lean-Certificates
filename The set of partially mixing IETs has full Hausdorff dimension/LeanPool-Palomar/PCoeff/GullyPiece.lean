module

public import PCoeff.GullyJump

/-! # Decomposition at the first block of low positions -/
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


theorem Dip.piece (h : Dip W S z A b c τ) :
    ∃ U D V, W = U++D++V ∧ D ≠ [] ∧ (∀ n ∈ D, n ∈ S) ∧
      (∀ n ∈ U, n ∉ S) ∧ A + spanLen U z ≤ c ∧
      (∀ U₁ n U₂, U = U₁++n::U₂ → b ≤ A + spanLen U₁ z) ∧
      High z (A + spanLen (U++D) z) b V := by
  obtain ⟨U,m,Y,he,hm,hU⟩ := earliest (fun n ↦ n ∈ S) h.present
  obtain ⟨D,V,hY,hD,hV⟩ := leading S Y
  subst Y
  have hl := h.low _ _ _ he hm
  refine ⟨U,m::D,V,by simpa using he,by simp,?_,hU,hl,?_,?_⟩
  · intro n hn
    rcases List.mem_cons.mp hn with rfl|hn
    · exact hm
    exact hD _ hn
  · rintro U₁ n U₂ hn
    subst U
    exact h.to_low (V:=m::(D++V)) he ⟨n,List.mem_cons_self,hU n (by simp)⟩ hl
  intro L H hL he'
  have hn : ∃ n ∈ ((m::D)++L), n ∉ S := by
    cases L with
    | nil => contradiction
    | cons n T => exact ⟨n,by simp,hV n _ he'⟩
  have hh : W = U++((m::D)++L)++H := by simp [he,he']
  have hb := h.from_low hh hn hl
  rw [← List.append_assoc,spanLen_append,← add_assoc] at hb
  exact hb

end Gully

end Shoal


end Sea
end Riding
end Defect
end PMix.Fixed
