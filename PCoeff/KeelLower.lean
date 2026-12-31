module

public import PCoeff.RidingPassage
public import PCoeff.BeamNext

/-! # Crossing the terminal edge below the last top interval -/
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
theorem backward (Z : PMix.Zip.Chart H P d p x z) (hd : 0 < d) (hx : ∀ j, 0 < x j)
    (he : R p x i + x i = L p x o + x o) (ha : R p x j = R p x o + x o)
    (hy : y ∈ Ico 0 (roof p z i)) (ht : R p z j ≤ y-roof p z i-roof p z o) :
    AtEdge H P p x i y (P (L p x j) (roof p z j + (y-roof p z i-roof p z o))) := by
  let a := min (min d (x o)) (x i)
  have hp : 0 < a := lt_min (lt_min hd (hx _)) (hx _)
  have had : a ≤ d := (min_le_left _ _).trans (min_le_left _ _)
  have hao : a ≤ x o := (min_le_left _ _).trans (min_le_right _ _)
  apply launch Z hx hy (a:=a) ⟨hp,min_le_right _ _⟩
  have hv : y-roof p z i-roof p z o < 0 := by linarith only [hy.2,Z.pos o]
  have ht' := Z.over j 0 ⟨le_rfl,hx j⟩ (y-roof p z i-roof p z o)
  rw [add_zero,add_zero] at ht'
  rw [ht',Z.bottom _ _ ⟨ht,hv⟩ _ ⟨hp,had⟩,ha,add_sub_assoc,
    ← Z.over o _ ⟨sub_nonneg.mpr hao,sub_lt_self _ hp⟩,add_sub_cancel,← add_sub_assoc,
    ← he,add_sub_assoc,← Z.over i _ ⟨sub_nonneg.mpr (min_le_right _ _),sub_lt_self _ hp⟩,
    add_sub_cancel]

end Keel
end Riding
end Defect
end PMix.Fixed
