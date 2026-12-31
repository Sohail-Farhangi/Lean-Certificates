module

public import PCoeff.SeaWidth
public import PCoeff.CordShallow

/-! # Reading a sail from its last step -/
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


theorem final_step (hp : Sail p z i r U j) (hn : U ≠ []) :
    ∃ V l, U = V ++ [l] ∧ Sail p z i r V l ∧ Next p z l j (r-spanLen V z) := by
  induction hp with
  | stay => contradiction
  | @step i o j r U he h ih =>
    by_cases hu : U = []
    · subst U
      cases h
      exact ⟨[],i,rfl,.stay i r,by simpa [spanLen] using he⟩
    obtain ⟨V,l,rfl,hV,hf⟩ := ih hu
    exact ⟨i::V,l,rfl,.step he hV,by
      rw [show spanLen (i::V) z = z i + spanLen V z by simp [spanLen],← sub_sub]
      exact hf⟩

theorem avoid (hp : p.Valid) (h : Path (After p.top) i U j) (hl : l ∈ U) :
    ¬ Terminal p.top l := by
  intro ht
  induction h with
  | stop => simp at hl
  | step ha _ ih =>
    rcases List.mem_cons.mp hl with h|h
    · subst l
      exact no_next hp.1 (fun a ↦ (hp.2.2 a).1) ht ha
    exact ih h

theorem extend (h : Path (After p.top) i U j) (ha : After p.top j l) :
    Path (After p.top) i (U++[j]) l := h.join (.step ha (.stop l))

end Sea
end Riding
end Defect
end PMix.Fixed
