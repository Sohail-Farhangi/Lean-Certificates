module

public import PCoeff.GlenMiddle

/-! # Signed translates of a first-entry set are mutually disjoint -/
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


namespace Glen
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


theorem separated (hu : u ∈ Fresh b g) (hv : v ∈ Fresh b g) :
    |u-v| < |g| := by
  obtain ⟨hu,hu'⟩ := hu
  obtain ⟨hv,hv'⟩ := hv
  rw [Set.mem_Ico,not_and_or] at hu' hv'
  rw [abs_lt]
  rcases hu' with h|h <;> rcases hv' with h'|h' <;> constructor <;>
    linarith only [hu.1,hv.1,hu.2,hv.2,h,h',le_abs_self g,neg_le_abs g]

def run (F : Set ℝ) (g : ℝ) (m : ℕ) :=
  ⋃ n ∈ Finset.range m, (· + -((↑(m+n:ℕ):ℝ)*g)) ⁻¹' F

theorem run_size (hF : MeasurableSet F) (hs : F ⊆ Fresh b g) (m : ℕ) :
    volume.real (run F g m) = m*volume.real F := by
  have hf : volume F ≠ ∞ := measure_ne_top_of_subset
    (show F ⊆ Ico 0 b from fun _ ha ↦ (hs ha).1) measure_Ico_lt_top.ne
  rw [run,measureReal_biUnion_finset _ (fun n _ ↦ hF.preimage
    (measurable_id'.add_const _)) (fun n _ ↦ by rw [measure_preimage_add_right]; exact hf)]
  · simp only [measureReal_def,measure_preimage_add_right,Finset.sum_const,
      Finset.card_range,nsmul_eq_mul]
  intro i _ j _ hij
  apply Set.disjoint_left.mpr
  intro v hv hw
  have hh := separated (hs hv) (hs hw)
  change |v + -((↑(m+i:ℕ):ℝ)*g)-(v + -((↑(m+j:ℕ):ℝ)*g))| < |g| at hh
  push_cast at hh
  rw [show v + -(((m:ℝ)+i)*g)-(v + -(((m:ℝ)+j)*g)) = ((j:ℝ)-i)*g by ring,abs_mul] at hh
  have h₀ : (1:ℝ) ≤ |(j:ℝ)-i| := by
    rcases lt_or_gt_of_ne hij with h|h
    · have h' : (i:ℝ)+1 ≤ j := by exact_mod_cast h
      linarith only [h',le_abs_self ((j:ℝ)-i)]
    have h' : (j:ℝ)+1 ≤ i := by exact_mod_cast h
    linarith only [h',neg_le_abs ((j:ℝ)-i)]
  exact (not_lt.mpr (le_mul_of_one_le_left (abs_nonneg g) h₀)) hh

end Glen
end Riding
end Defect
end PMix.Fixed
