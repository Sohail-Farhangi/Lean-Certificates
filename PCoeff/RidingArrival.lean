module

public import PCoeff.RidingRise
public import PCoeff.RidingDominant

/-! # Itineraries from the top part of a rectangle -/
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

omit [MeasurableEq X] [IsFiniteMeasure μ]


theorem lift (Z : Floor W p x z d P) (hu : u ∈ Ico 0 (x i))
    (hf : follows p x V (R p x i+u) (L p x j+v))
    (he : t = y - Edge.cost (height p z) V - L p z j) :
    W.V.move (height p z i) (P (L p x i+u) y) = cell P p x z j v t := by
  rw [Z.up,height_roof,add_comm y,Z.over _ _ hu]
  have hh := climb Z hf (y - Edge.cost (height p z) V)
  rw [show Edge.cost (height p z) V + (y - Edge.cost (height p z) V) = y by ring] at hh
  rw [hh,cell,he]
  congr 1
  ring

theorem arrival (Z : Floor W p x z d P) (hu : u ∈ Ico 0 (x i)) (hy : 0 ≤ y) :
    ∃ V j v t, follows p x V (R p x i+u) (L p x j+v) ∧ v ∈ Ico 0 (x j) ∧
      Here p z j t ∧ t = y - Edge.cost (height p z) V - L p z j ∧
      W.V.move (height p z i) (P (L p x i+u) y) = cell P p x z j v t := by
  have ha : R p x i + u ∈ base x :=
    piece_subset_base Z.valid.2.1 (fun j ↦ (Z.valid.2.2 j).2) Z.widths i
      ⟨le_add_of_nonneg_right hu.1,add_lt_add_right hu.2 _⟩
  obtain ⟨V,j,b,hf,hb,hh⟩ := rise Z ha hy i
  let v := b - L p x j
  have hv : v ∈ Ico 0 (x j) := by
    change b ∈ Ico (L p x j) (L p x j+x j) at hb
    exact ⟨sub_nonneg.mpr hb.1,sub_lt_iff_lt_add'.mpr hb.2⟩
  have he : b = L p x j+v := by unfold v; ring
  rw [he] at hf
  refine ⟨V,j,v,_,hf,hv,?_,rfl,lift Z hu hf rfl⟩
  unfold Here
  rw [show L p z j + (y - Edge.cost (height p z) V - L p z j) = y - Edge.cost (height p z) V by ring]
  rw [height_roof] at hh
  exact hh

end Riding

end Defect

end PMix.Fixed
