module

public import PCoeff.SeaMargins

/-! # Heights of all upper edges, continuing across the last upper interval -/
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

namespace Crest

def low (z : Fin k → ℝ) (r : ℝ) (U : List (Fin k)) :=
  ∀ V i B, U = V++i::B → r < spanLen (V++[i]) z

theorem low.head (h : low z r (i::U)) : r < z i := by
  simpa [spanLen] using h [] i U rfl

theorem low.tail (h : low z r (i::U)) : low z (r-z i) U := by
  intro V j B he
  have ht := h (i::V) j B (by rw [he]; rfl)
  rw [List.cons_append,show spanLen (i::(V++[j])) z =
    z i + spanLen (V++[j]) z by simp [spanLen]] at ht
  linarith

theorem low.mono (h : low z r U) (ha : a ≤ r) : low z a U :=
  fun V i B he ↦ ha.trans_lt (h V i B he)

theorem low.glue (h : low z r U) (h' : low z (r-spanLen U z) V) :
    low z r (U++V) := by
  induction U generalizing r with
  | nil => simpa [spanLen] using h'
  | cons i U ih =>
    rw [show spanLen (i::U) z = z i + spanLen U z by simp [spanLen],← sub_sub] at h'
    intro W j B he
    cases W with
    | nil =>
      have ha := (List.cons.inj he).1
      subst j
      simpa [spanLen] using h.head
    | cons o W =>
      obtain ⟨rfl,hb⟩ := List.cons.inj he
      have ht := ih h.tail h' W j B hb
      simpa [spanLen,add_comm] using sub_lt_iff_lt_add.mp ht
end Crest

end Sea
end Riding
end Defect
end PMix.Fixed
