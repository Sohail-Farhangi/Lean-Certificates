module

public import PCoeff.CoveHigh

/-! # Selecting the least cumulative post on a finite word -/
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

namespace Cove
variable {τ ρ : ℝ} {W D₁ D₂ : List (Fin k)} {d₀ : Fin k → Fin k → Prop}


theorem High.weaken (hh : High z A b W) (ha : a ≤ b) : High z A a W :=
  fun U V hn he ↦ ha.trans (hh U V hn he)

theorem High.cons (hi : b ≤ A+z i) (hh : High z (A+z i) b W) :
    High z A b (i::W) := by
  intro U V hn he
  cases U with
  | nil => contradiction
  | cons j U =>
    obtain ⟨rfl,hU⟩ := List.cons.inj he
    by_cases hu : U = []
    · simpa [hu,spanLen] using hi
    simpa [spanLen,add_assoc] using hh U V hu hU

theorem lowest (hn : W ≠ []) (z : Fin k → ℝ) (A : ℝ) :
    ∃ U j V, W = U++j::V ∧ High z A (A+spanLen (U++[j]) z) W := by
  induction W generalizing A with
  | nil => contradiction
  | cons i W ih =>
    by_cases hw : W = []
    · subst W
      refine ⟨[],i,[],rfl,High.cons (by simp [spanLen]) ?_⟩
      simp only [High,List.nil_eq_append_iff]
      exact fun _ _ hn h ↦ (hn h.1).elim
    obtain ⟨U,j,V,he,hh⟩ := ih hw (A+z i)
    rcases le_total (A+z i) (A+z i+spanLen (U++[j]) z) with h|h
    · refine ⟨[],i,W,rfl,?_⟩
      simpa [spanLen] using High.cons (i:=i) le_rfl (hh.weaken h)
    refine ⟨i::U,j,V,by rw [he]; rfl,?_⟩
    simpa [spanLen,add_assoc] using High.cons h hh

end Cove

end Sea
end Riding
end Defect
end PMix.Fixed
