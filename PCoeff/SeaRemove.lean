module

public import PCoeff.SeaCrest
public import PCoeff.SeaLow

/-! # Pulling off an upper segment including possible wrapping -/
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


theorem remove (hp : p.Valid) (h : Path (edge p) i U j) (hb : low z r U)
    (ha : admits p z i l (U++V) r) : admits p z j l V (r-spanLen U z) := by
  induction h generalizing r with
  | stop => simpa [spanLen] using ha
  | @step i m j U hn _ ih =>
    obtain ⟨B,hB,he⟩ := ha
    cases hB with
    | stay =>
      have hh := (perm_of he).length_eq
      simp at hh
    | @step i n j' r B hn' h' =>
      have hm := start hp hn (hn'.resolve_left fun h ↦ hb.head.not_ge (sub_nonneg.mp h.1)).2
      subst n
      rw [List.cons_append,cons_vector i B,cons_vector i (U++V)] at he
      rw [show spanLen (i::U) z = z i + spanLen U z by simp [spanLen],← sub_sub]
      exact ih hb.tail ⟨B,h',add_left_cancel he⟩

theorem clear (h : Path (edge p) i U j) (hb : low z r U) : admits p z i j U r := by
  refine ⟨U,?_,rfl⟩
  induction h generalizing r with
  | stop => exact .stay _ _
  | @step i m j U hn _ ih =>
    exact .step (.inr ⟨sub_neg.mpr hb.head,hn⟩) (ih hb.tail)

end Crest

end Sea
end Riding
end Defect
end PMix.Fixed
