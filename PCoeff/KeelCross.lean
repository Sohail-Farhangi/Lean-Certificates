module

public import PCoeff.KeelLower

/-! # Horizontal crossing in either sign of the total suspension coordinate -/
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


namespace Keel
variable {l : Fin k} {N : ℕ}


omit [MeasurableSpace X] [MeasurableEq X] in
theorem crossing (Z : PMix.Zip.Chart H P d p x z) (hp : p.Valid) (hd : 0 < d)
    (hx : ∀ j, 0 < x j) (hr : Here p z i r) :
    ∃ j, Here p z j (r-z i) ∧
      AtEdge H P p x i (L p z i+r) (P (L p x j) (L p z j+(r-z i))) := by
  have hz (j) : 0 < height p z j := by rw [height_roof]; exact Z.pos _
  have ht := fun m ↦ (hp.2.2 m).1
  have hb := fun m ↦ (hp.2.2 m).2
  obtain ⟨o,ho⟩ := terminal_of (ht i)
  obtain ⟨b,hb'⟩ := terminal_of (hb i)
  have h₀ (j : Fin k) (h : Next p z i j r) := h.travel Z hp hd hx hr
  rcases le_or_gt 0 (r-z i) with h|h
  · by_cases hi : i = b
    · subst b
      obtain ⟨j,ha⟩ := hb'.next hp.2.1 hb (different hp hz ho hb')
      have he (v : Fin k → ℝ) : R p v i + v i = L p v o + v o :=
        (hb'.total hp.2.1 hb v).trans (ho.total hp.1 ht v).symm
      have hf : R p z j = R p z o + z o := ha _
      have hh : L p z j+(r-z i) = roof p z j +
          (L p z i+r-roof p z i-roof p z o) := by
        unfold roof; linarith only [he z,hf]
      have hl : R p z j ≤ L p z i+r-roof p z i-roof p z o := by
        unfold roof; linarith only [he z,hf,h]
      refine ⟨j,⟨add_nonneg (Z.above _) h,?_⟩,?_⟩
      · linarith only [hh,hr.2,Z.pos o]
      rw [hh]
      exact backward Z hd hx (he _) (ha _) hr hl
    obtain ⟨j,ha⟩ := hb'.next hp.2.1 hb hi
    exact ⟨j,h₀ j (.inl ⟨h,ha⟩)⟩
  by_cases hi : i = o
  · subst o
    obtain ⟨j,ha⟩ := ho.next hp.1 ht (different hp hz ho hb').symm
    exact ⟨j,h₀ j (.inr ⟨h,.inr ⟨ho,b,hb',ha⟩⟩)⟩
  obtain ⟨j,ha⟩ := ho.next hp.1 ht hi
  exact ⟨j,h₀ j (.inr ⟨h,.inl ha⟩)⟩

end Keel
end Riding
end Defect
end PMix.Fixed
