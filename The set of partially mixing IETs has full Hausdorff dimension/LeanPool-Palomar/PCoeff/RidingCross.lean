module

public import PCoeff.RidingLaunch

/-! # Horizontal crossings through an ordinary edge -/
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

omit [MeasurableSpace X] [MeasurableEq X]

theorem upper (Z : PMix.Zip.Chart H P d p x z) (hd : 0 < d) (hx : ∀ j, 0 < x j)
    (ha : ∀ v, L p v j = L p v i + v i) (hy : y ∈ Ico 0 (roof p z i))
    (ht : y < L p z j) :
    AtEdge H P p x i y (P (L p x j) y) := by
  let a := min d (x i)
  have hp : 0 < a := lt_min hd (hx _)
  apply launch Z hx hy (a:=a) ⟨hp,min_le_right _ _⟩
  rw [Z.top _ _ ⟨hy.1,ht⟩ _ ⟨hp,min_le_left _ _⟩,ha x,add_sub_assoc]

theorem lower (Z : PMix.Zip.Chart H P d p x z) (hd : 0 < d) (hx : ∀ j, 0 < x j)
    (ha : ∀ v, R p v j = R p v i + v i) (hy : y ∈ Ico 0 (roof p z i))
    (ht : R p z j ≤ y - roof p z i) :
    AtEdge H P p x i y (P (L p x j) (roof p z j + (y - roof p z i))) := by
  let a := min d (x i)
  have hp : 0 < a := lt_min hd (hx _)
  apply launch Z hx hy (a:=a) ⟨hp,min_le_right _ _⟩
  have hz : y - roof p z i ∈ Ico (R p z j) 0 := ⟨ht,sub_neg.mpr hy.2⟩
  have ht' := Z.over j 0 ⟨le_rfl,hx j⟩ (y-roof p z i)
  rw [add_zero,add_zero] at ht'
  rw [ht',Z.bottom _ _ hz _ ⟨hp,min_le_left _ _⟩,ha x,add_sub_assoc,
    ← Z.over i _ ⟨sub_nonneg.mpr (min_le_right _ _),sub_lt_self _ hp⟩,show roof p z i + (y - roof p z i) = y by ring]

end Riding

end Defect

end PMix.Fixed
