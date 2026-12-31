module

public import PCoeff.WindSweep
public import PCoeff.PierSingle
public import PCoeff.FlintLock
public import PCoeff.WakeWord

/-! # Terminal columns have distinguishable nonzero multiples -/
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


namespace Windward
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [MeasurableEq X] [IsFiniteMeasure μ]

open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet PathCost
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}

open Prism RankBand.Harbor RankBand.Harbor.Flint Prism.Hinge.Strand.Gate Traverse.Region Matrix
variable {n₁ : ℕ}


theorem norm_one (hp : p.Valid) (hz : 0 < height p z i) :
    ‖height p (Pi.single i 1)‖ = 1 := by
  refine le_antisymm (Bay.Helm.unit_bound hp _) ?_
  have hd := grid_height p (vector_grid [i])
  rw [vector_one] at hd
  refine hd.lower ?_
  intro h
  have he := Arc.dual hp z (Pi.single i 1)
  rw [dotProduct_single,mul_one,h,zero_dotProduct] at he
  rw [height_jump,Pi.neg_apply,he,neg_zero] at hz
  exact lt_irrefl _ hz

theorem distinguish (hp : p.Valid) (hz : ∀ m, 0 < height p z m) (hs : Simple p)
    (hn : 0 < N)
    (he : (N:ℝ) • height p (Pi.single i 1) = (n₁:ℝ) • height p (Pi.single j 1)) :
    i = j := by
  have h := congrArg norm he
  rw [norm_smul,norm_smul,norm_one hp (hz i),norm_one hp (hz j),mul_one,mul_one,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg (Nat.cast_nonneg _)] at h
  rw [← h] at he
  have hv := smul_right_injective (Fin k → ℝ) (show (N:ℝ) ≠ 0 by positivity) he
  apply hs
  intro v
  have ha := Arc.dual hp v (Pi.single i 1)
  rw [hv,← Arc.dual hp,dotProduct_single,dotProduct_single,mul_one,mul_one] at ha
  rw [height_jump,Pi.neg_apply,Pi.neg_apply,ha]

end Windward
end Riding
end Defect
end PMix.Fixed
