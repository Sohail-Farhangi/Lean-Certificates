module

public import PCoeff.RidingTest

/-! # Resolving a vertical path into successive returns -/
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


theorem rise_bounded (Z : Floor W p x z d P)
    (hK : ∀ j, M ≤ height p z j)
    (ha : a ∈ base x) (ht : 0 ≤ t) {N : ℕ} (hn : t < N * M) :
    ∃ V j b, follows p x V a b ∧ b ∈ piece p.top x j ∧
      t - Edge.cost (height p z) V ∈ Ico 0 (height p z j) := by
  induction N generalizing a t with
  | zero => simp at hn; exact (hn.not_ge ht).elim
  | succ N ih =>
    obtain ⟨i,hi⟩ := Z.valid.top_cover ha
    rcases lt_or_ge t (height p z i) with h|h
    · refine ⟨[],i,a,rfl,hi,?_⟩
      have hh : Edge.cost (height p z) [] = 0 := by
        simp [Edge.cost,dotProduct,vector,Rauzy.visits]
      rw [hh,sub_zero]
      exact ⟨ht,h⟩
    have h' : t-height p z i < N * M := by push_cast at hn; linarith only [hn,hK i]
    obtain ⟨V,j,b,hV,hb,he⟩ := ih (Z.valid.iet_mem Z.widths hi) (sub_nonneg.mpr h) h'
    refine ⟨i::V,j,b,⟨hi,hV⟩,hb,?_⟩
    rw [show i::V = [i]++V from rfl,cost_add,cost_one,← sub_sub]
    exact he

theorem rise (Z : Floor W p x z d P) (ha : a ∈ base x) (ht : 0 ≤ t) (i : Fin k) :
    ∃ V j b, follows p x V a b ∧ b ∈ piece p.top x j ∧
      t - Edge.cost (height p z) V ∈ Ico 0 (height p z j) := by
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ (height p z) ⟨i,Finset.mem_univ i⟩
  obtain ⟨N,hn⟩ := exists_nat_gt (t / height p z j)
  exact rise_bounded Z (fun l ↦ hj l (Finset.mem_univ _))
    ha ht ((div_lt_iff₀ (Z.high j)).mp hn)

end Riding

end Defect

end PMix.Fixed
