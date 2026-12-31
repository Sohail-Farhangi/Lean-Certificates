module

public import PCoeff.ShoalTop
public import PCoeff.ShoalBottom
public import PCoeff.CoveHigh
public import PCoeff.PrismIncident

/-! # Reading the obstruction off an initial segment of the opposite row -/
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


theorem barrier (hj : j ∉ B) (hn : n ∈ B) : ¬ After (B++C) j n := by
  intro ha
  have he := ha (Pi.single j 1)
  rw [position_in _ _ hn,pos_other _ hj,Pi.single_eq_same] at he
  have hpos := Shape.pos0 (B++C) (x:=Pi.single j 1) (fun m ↦ by
    by_cases h : m = j <;> simp [h]) j
  linarith

theorem barrier_under (_hp : p.Valid) (ht : p.top = B++C)
    (hj : j ∉ B) (hn : n ∈ B)
    (hl : Terminal p.bottom l) (hl' : l ∉ B) : ¬ Crest.edge p j n := by
  rintro (he|⟨_,m,hm,he⟩)
  · rw [ht] at he
    exact barrier hj hn he
  rw [last_unique hm hl,ht] at he
  exact barrier hl' hn he

theorem stem {D : Fin k → Fin k → Prop} (h : Path D i (U++V) l) :
    ∃ o, Path D i U o ∧ Path D o V l := by
  induction U generalizing i with
  | nil => exact ⟨i,.stop _,h⟩
  | cons j U ih =>
    obtain ⟨rfl,m,he,hv⟩ := h.out
    obtain ⟨o,ho,ht⟩ := ih hv
    exact ⟨o,.step he ho,ht⟩

theorem pieces {D : Fin k → Fin k → Prop} (h : Path D i (U++(j::W)++V) l) :
    Path D i U j ∧ ∃ o, Path D j (j::W) o ∧ Path D o V l := by
  rw [List.append_assoc] at h
  obtain ⟨o,hu,hv⟩ := stem h
  have he := hv.out.1
  subst o
  exact ⟨hu,stem hv⟩

end Shoal


end Sea
end Riding
end Defect
end PMix.Fixed
