module

public import PCoeff.CordBlock

/-! # A consecutive row segment gives a path -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

namespace Strand
open Mosaic PMix.Fixed.Prism.Hinge.Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

namespace Cord
variable {g h m n : Fin k} {D E W A₁ A₂ : List (Fin k)}
variable {d₀ d₁ : Fin k → Fin k → Prop}


theorem segment (hs : W = A++(i::U)++j::B) (hn : W.Nodup) :
    Path (After W) i (i::U) j := by
  induction U generalizing i A with
  | nil =>
    simp at hs
    rw [hs] at hn ⊢
    exact .step (nextOf hn) (.stop _)
  | cons m U ih =>
    have hh : After W i m := by
      simp at hs
      rw [hs] at hn ⊢
      exact nextOf hn
    exact .step hh (ih (A:=A++[i]) (by simp [hs]))

theorem Path.out (h : Path d₀ i (j::U) m) :
    i = j ∧ ∃ a, d₀ j a ∧ Path d₀ a U m := by
  cases h with
  | step h h' => exact ⟨rfl,_,h,h'⟩

theorem Path.atEnd (h : Path d₀ i (U++[m]) j) :
    Path d₀ i U m ∧ d₀ m j := by
  induction U generalizing i with
  | nil =>
    obtain ⟨rfl,a,ha,h⟩ := h.out
    cases h
    exact ⟨.stop _,ha⟩
  | cons a U ih =>
    obtain ⟨rfl,b,hb,ht⟩ := h.out
    exact ⟨.step hb (ih ht).1,(ih ht).2⟩

end Cord

end Strand

end Hinge

end Prism
end PMix.Fixed
