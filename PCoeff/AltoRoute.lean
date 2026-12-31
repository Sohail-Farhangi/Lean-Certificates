module

public import PCoeff.AltoContains

/-! # An ordered pair of visits supplies a complete return word -/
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


namespace Alto
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [MeasurableEq X] [IsFiniteMeasure μ]

open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}

open PathCost Traverse.Region
variable {n₀ m₀ : ℕ} {c₀ r₁ r₂ : ℝ}

open Meter

open Patrol Matrix
variable {J : List (Arrow (Fin k))}


theorem route (Z : Floor W p x z d P) (hi : i ≠ j)
    (hu : u ∈ Ico 0 (x i)) (hy : y ∈ Ico 0 (height p z i))
    (ht : 0 ≤ t) (hj : W.V.move t (P (L p x i+u) y) ∈ inside P p x z j (Ico 0 (x j))) :
    ∃ U b, follows p x (i::U) (L p x i+u) b ∧ b ∈ piece p.top x j ∧
      Edge.cost (height p z) (i::U) ≤ y+t := by
  obtain ⟨v,hv,r,hr,he⟩ := hj
  have ha : L p x i+u ∈ piece p.top x i := cell_piece hu
  obtain ⟨V,o,b,hb,ho,ht'⟩ := Riding.rise Z
    (piece_subset_base Z.valid.1 (fun j ↦ (Z.valid.2.2 j).1) Z.widths i ha)
    (add_nonneg hy.1 ht) i
  let w := b-L p x o
  have hw : w ∈ Ico 0 (x o) :=
    ⟨sub_nonneg.mpr ho.1,sub_lt_iff_lt_add'.mpr ho.2⟩
  have h₁ : P (L p x o+w) (y+t-Edge.cost (height p z) V) = P (L p x j+v) r := by
    rw [show L p x o+w = b by unfold w; ring,← Riding.climb Z hb,add_sub_cancel,
      ← Z.up,he]
  obtain ⟨rfl,_,_⟩ := coords Z hw hv ht' hr h₁
  cases V with
  | nil =>
    rw [follows] at hb
    subst b
    exact (hi (piece_unique Z.widths ha ho (Z.valid.2.2 _).1 (Z.valid.2.2 _).1)).elim
  | cons m U =>
    have hm := hb
    rw [follows] at hm
    obtain rfl := piece_unique Z.widths ha hm.1 (Z.valid.2.2 _).1 (Z.valid.2.2 _).1
    exact ⟨U,_,hb,ho,sub_nonneg.mp ht'.1⟩

end Alto
end Riding
end Defect
end PMix.Fixed
