module

public import PCoeff.Loom
public import PCoeff.LoomLabels

/-! # Sorting complete words in the two rows -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

variable {v : Fin k → ℝ}

namespace Thread
variable {e : Arrow (Fin k)} {C D : Fin k → List Bool} {y : Fin k → ℝ} {σ : Side}

open Rank
variable {α : Type} [Fintype α] {Y Z : α → ℝ} {F' : α → Fin k} {K : Fin k → List α} {m n : ℕ}


theorem flat_order (hx : ∀ i, 0 < x i) (hn : A.Nodup)
    (ha : ∀ i, Z i ∈ piece A x (F' i))
    (ho : ∀ i j, F' i = F' j → Y i ≤ Y j → Z i ≤ Z j) :
    (A.flatMap (samples F' Y)).Pairwise (fun i j ↦ Z i ≤ Z j) := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro i _
    exact (samples_order _ _ _).imp_of_mem fun ha hb h ↦
      ho _ _ ((samples_mem.mp ha).trans (samples_mem.mp hb).symm) h
  refine (order_pieces hx hn).imp ?_
  intro i j hij u hu v hv
  have h₁ := (ha u).2.le
  have h₂ := (ha v).1
  rw [samples_mem.mp hu] at h₁
  rw [samples_mem.mp hv] at h₂
  exact h₁.trans (hij.trans h₂)

theorem input_order (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (ha : ∀ i, Y i ∈ piece p.top x (F' i)) :
    (p.top.flatMap (samples F' Y)).Pairwise (fun i j ↦ Y i ≤ Y j) :=
  flat_order hx hp.1 ha (fun _ _ _ h ↦ h)

theorem output_order (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (ha : ∀ i, Y i ∈ piece p.top x (F' i)) :
    (p.bottom.flatMap (samples F' Y)).Pairwise (fun i j ↦ p.iet x (Y i) ≤ p.iet x (Y j)) := by
  refine flat_order hx hp.2.1 (fun i ↦ arrives hp hx (ha i)) ?_
  intro i j hij h
  rw [hp.iet_apply hx (ha i),hp.iet_apply hx (ha j),hij]
  exact add_le_add_left h _

end Thread

end Hinge

end Prism
end PMix.Fixed
