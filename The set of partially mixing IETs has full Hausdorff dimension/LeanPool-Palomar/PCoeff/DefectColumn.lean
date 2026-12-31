module

public import PCoeff.DefectFloor

/-! # From one reliable point of the base to an entire column -/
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

variable (Z : Floor W p x z d P)

omit [MeasurableEq X] [IsFiniteMeasure μ]
include Z


def FlatBase (W : Axes μ) (x : Fin k → ℝ) (P : ℝ → ℝ → X) (d : ℝ) :=
  ∀ u ∈ base x, ∀ v ∈ base x, ∀ y ∈ Ico (0:ℝ) d,
    W.H.move (v-u) (P u y) = P v y

theorem Floor.propagate (hb : FlatBase W x P d) (ha : a ∈ base x)
    (ha' : a+s ∈ base x) (hb₀ : b ∈ Ico 0 d) (hb₁ : b+v ∈ Ico 0 d)
    (h : W.V.move t (P a b) = P (a+s) (b+v))
    (hu : u ∈ Ico 0 (x i)) (hu' : u+s ∈ Ico 0 (x i)) (hy : y ∈ Ico 0 (height p z i))
    (hh : P a b ∉ clash W (L p x i+u-a) t) :
    P (L p x i+u) y ∉ miss W s (t-v) := by
  have hi {c : ℝ} (hc : c ∈ Ico 0 (x i)) : L p x i+c ∈ base x := by
    apply piece_subset_base Z.valid.1 (fun j ↦ (Z.valid.2.2 j).1) Z.widths i
    exact ⟨le_add_of_nonneg_right hc.1,add_lt_add_right hc.2 _⟩
  have he := Classical.not_not.mp (show ¬ W.V.move t
    (W.H.move (L p x i+u-a) (P a b)) ≠ W.H.move (L p x i+u-a)
      (W.V.move t (P a b)) from hh)
  rw [hb _ ha _ (hi hu) _ hb₀,h,
    show L p x i+u-a = L p x i+(u+s)-(a+s) by ring,
    hb _ ha' _ (hi hu') _ hb₁,Z.up] at he
  have he' := congrArg (W.V.move (y-(b+v))) he
  rw [Z.up,Z.up,show b+t+(y-(b+v)) = y+(t-v) by ring,show b+v+(y-(b+v)) = y by ring] at he'
  intro hm
  apply hm
  rw [Z.up,he']
  rw [height_roof] at hy
  exact Z.along _ _ _ _ hu hu' hy

end Defect

end PMix.Fixed
