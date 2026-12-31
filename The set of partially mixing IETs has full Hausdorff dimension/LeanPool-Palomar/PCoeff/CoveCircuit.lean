module

public import PCoeff.CoveRails

/-! # Following the top row through a single turn at its end -/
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


theorem around (hp : p.Valid) (ht : p.top = W++i::V)
    (hb : Terminal p.bottom j) (ha : After p.top j h) :
    Path (Crest.edge p) i (i::V) h := by
  induction V generalizing W i with
  | nil => exact .step (.inr ⟨⟨W,ht⟩,j,hb,ha⟩) (.stop _)
  | cons m V ih =>
    have hn := hp.1
    rw [ht] at hn
    have he : After p.top i m := ht.symm ▸ nextOf hn
    exact .step (.inl he) (ih (W:=W++[i]) (by simp [ht]))

namespace Rails
variable (L₀ : Rails p i j U V B)
include L₀

theorem circuit : Path (Crest.edge p) i (i::(V++U)) i := by
  obtain ⟨_,m,h₁,h₂⟩ := L₀.upper_path.out
  exact (around L₀.valid L₀.top ⟨_,L₀.bot⟩ h₁).join (h₂.change fun _ _ _ ↦ Or.inl)

theorem avoids : Crest.avoids p (i::(V++U)) := by
  intro m hm ht
  have he := last_unique ht (show Terminal p.bottom j from ⟨_,L₀.bot⟩)
  subst m
  have hn := L₀.valid.1
  rw [L₀.top,List.cons_append] at hn
  apply (List.nodup_cons.mp hn).1
  simp at hm ⊢
  tauto

end Rails

end Cove

end Sea
end Riding
end Defect
end PMix.Fixed
