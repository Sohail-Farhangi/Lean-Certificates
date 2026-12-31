module

public import PCoeff.CoveFirst

/-! # Opposite row origins and the two possible labelings -/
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


theorem origins_differ (ha : ∀ m, 0 < height p z m)
    (ht : First p.top i) (hb : First p.bottom i) : False := by
  obtain ⟨U,hu⟩ := ht
  obtain ⟨V,hv⟩ := hb
  have h := ha i
  simp [height_eq,Suspend.up,dn,hu,hv,position] at h

theorem Apart.opposite (h : Apart z τ) (hp : p.Valid) (hc : z ∈ cone p)
    (ha : ∀ m, 0 < height p z m)
    (ht : min (Suspend.up p z i) (Suspend.up p z j) ≤ τ)
    (hb : min (dn p z i) (dn p z j) ≤ τ) :
    First p.top j ∧ First p.bottom i ∨ First p.top i ∧ First p.bottom j := by
  rcases (min_le_iff.mp ht).imp (h.first_top hp hc) (h.first_top hp hc) with hi|hj <;>
    rcases (min_le_iff.mp hb).imp (h.first_bot hp hc) (h.first_bot hp hc) with hi'|hj'
  · exact (origins_differ ha hi hi').elim
  · exact Or.inr ⟨hi,hj'⟩
  · exact Or.inl ⟨hj,hi'⟩
  exact (origins_differ ha hj hj').elim

end Cove

end Sea
end Riding
end Defect
end PMix.Fixed
