module

public import PCoeff.FordCost

/-! # A single exceptional width pays all first-hit bands -/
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


namespace Ford
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [MeasurableEq X] [IsFiniteMeasure μ]

open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet PathCost
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}

open Prism RankBand.Harbor RankBand.Harbor.Flint Prism.Hinge.Strand.Gate Traverse.Region Matrix
variable {n₁ : ℕ} {M₀ : List (Arrow (Fin k))}

open Windward Gust
variable {n₂ : ℤ} {ε : ℝ}

open Glen
variable {D : Set ℝ} {m₂ : ℕ}


def Entries (p : Rows (Fin k)) (x : Fin k → ℝ) (l : Fin k)
    (D : Set ℝ) (c b g : ℝ) :=
  Fresh b g ∩ land p x l D c Set.univ

theorem fresh_meas (b g : ℝ) : MeasurableSet (Fresh b g) :=
  measurableSet_Ico.inter (measurableSet_Ico.compl.preimage (measurable_id'.sub_const g))

theorem all_paths (hp : p.Valid) (hx : ∀ i, 0 < x i) (hD : MeasurableSet D)
    (hG : MeasurableSet G) (hf : volume G ≠ ∞)
    (hF : MeasurableSet F) (hh : F ⊆ Entries p x l D c b g) :
    ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ Fresh b g ∧ volume.real F ≤ volume.real G+volume.real E ∧
      ∀ v ∈ E, Access p x l G (c+v) := by
  let H := land p x l D c G
  have he : volume H ≤ volume G := land_le hp hx hG hD _ _
  have hf' : volume H ≠ ∞ := ne_top_of_le_ne_top hf he
  have hb : volume (F \ H) ≠ ∞ := measure_ne_top_of_subset
    (show F \ H ⊆ Ico 0 b from fun _ hv ↦ (hh hv.1).1.1) measure_Ico_lt_top.ne
  refine ⟨F \ H,hF.diff (land_meas hG hD _ _ _ _),fun _ hv ↦ (hh hv.1).1,?_,?_⟩
  · have hs : F ⊆ H ∪ (F \ H) := fun v hv ↦ or_iff_not_imp_left.mpr (fun h ↦ ⟨hv,h⟩)
    exact (measureReal_mono hs (measure_union_ne_top hf' hb)).trans
      ((measureReal_union_le ..).trans (add_le_add (ENNReal.toReal_mono hf he) le_rfl))
  rintro v ⟨hv,hv'⟩
  obtain ⟨a,_,U,hu⟩ := (mem_land hp hx).mp (hh hv).2
  exact ⟨a,fun h ↦ hv' ((mem_land hp hx).mpr ⟨a,h,U,hu⟩),U,hu.1,hu.2.1⟩

end Ford
end Riding
end Defect
end PMix.Fixed
