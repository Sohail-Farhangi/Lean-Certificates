module

public import PCoeff.GustRun

/-! # Periodic extension of the finite comparison tests -/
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


namespace Gust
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

open Windward
variable {n₂ : ℤ} {ε : ℝ}


theorem step_mem (hu : room a (N*|s|) u) (hn : M₁ ≤ N) :
    u+M₁*s ∈ Ico 0 a := by
  apply room.mem (e:=0) _ le_rfl
  apply hu.shift
  rw [add_zero,abs_mul,Nat.abs_cast]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (abs_nonneg _)

theorem failed_iff (Z : Floor W p x z d P)
    (hu : room (x i) (N*|s|) u) (hv : room (x i) (N*|s|) v)
    (hy : y ∈ Ico 0 (height p z i)) (hb : b ∈ Ico 0 (height p z i))
    (he : v = u+n₂*p.jump x i) :
    P (L p x i+u) y ∈ failed W s t N ↔ P (L p x i+v) b ∈ failed W s t N := by
  simp only [failed,mem_iUnion,mem_preimage]
  apply exists_congr
  intro m
  apply exists_congr
  intro hm
  have hl := Finset.mem_range.mp hm
  rw [Z.along i _ _ _ (hu.mem (by positivity)) (step_mem hu hl.le) (by rwa [← height_roof]),
    Z.along i _ _ _ (hv.mem (by positivity)) (step_mem hv hl.le) (by rwa [← height_roof])]
  refine failure (n₂:=n₂) Z (step_mem hu hl.le) ?_ (step_mem hv hl.le) ?_ hy hb (by rw [he,add_right_comm])
  · simpa only [Nat.cast_succ,add_mul,one_mul,← add_assoc] using step_mem hu (Nat.succ_le_of_lt hl)
  · simpa only [Nat.cast_succ,add_mul,one_mul,← add_assoc] using step_mem hv (Nat.succ_le_of_lt hl)

end Gust
end Riding
end Defect
end PMix.Fixed
