module

public import PCoeff.SeaMargins

/-! # Uniqueness at the top terminal with a single omitted source -/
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


def edge (p : Rows (Fin k)) (i j : Fin k) :=
  After p.top i j ∨ (Terminal p.top i ∧ ∃ o, Terminal p.bottom o ∧ After p.top o j)

def avoids (p : Rows (Fin k)) (U : List (Fin k)) :=
  ∀ m ∈ U, ¬Terminal p.bottom m

theorem start (hp : p.Valid) (ha : edge p i j) (hb : edge p i l) : j = l := by
  have hh {a b} (h : Terminal p.top a) (h' : After p.top a b) := no_next hp.1 (fun a ↦ (hp.2.2 a).1) h h'
  rcases ha with ha|⟨ht,o,ho,ha⟩ <;> rcases hb with hb|⟨ht',m,hm,hb⟩
  · exact same_next hp ha hb
  · exact (hh ht' ha).elim
  · exact (hh ht hb).elim
  rw [last_unique ho hm] at ha
  exact same_next hp ha hb

theorem endpt (hp : p.Valid) (ha : edge p i j) (hb : edge p l j)
    (hi : ¬Terminal p.bottom i) (hl : ¬Terminal p.bottom l) : i = l := by
  rcases ha with ha|⟨ht,o,ho,ha⟩ <;> rcases hb with hb|⟨ht',m,hm,hb⟩
  · exact same_prev hp ha hb
  · exact (hi ((same_prev hp ha hb).symm ▸ hm)).elim
  · exact (hl (same_prev hp ha hb ▸ ho)).elim
  exact last_unique ht ht'

theorem distinct (hp : p.Valid) (hs : Solitary p) (ha : edge p i j)
    (hb : After p.bottom i j) : False := by
  let z : Fin k → ℝ := 0
  have h₀ : Next p z i j (z i-1) := Or.inr ⟨by linarith,ha⟩
  exact Under.block hp hs hb (by linarith : z i-1-z i < 0)
    ⟨[i],.step h₀ (.stay _ _),rfl⟩

end Crest

end Sea
end Riding
end Defect
end PMix.Fixed
