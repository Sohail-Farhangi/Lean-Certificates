module

public import PCoeff.BarrierBlank

/-! # A profile has no negative height before the landing label -/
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

namespace Barrier
open Prism.Shape
variable {l h : Fin k}


theorem first (hs : Sail p z j t U i) (hne : j ≠ i) : j ∈ U := by
  cases hs with
  | stay => exact (hne rfl).elim
  | step => exact List.mem_cons_self

theorem prefix_nonneg (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (he : vector U = profile p i j V) (hj : j ∈ U)
    (hl : L p x l ≤ L p x j) : R p (vector V) l ≤ L p (vector V) l := by
  have h := congrFun he l
  have hr := prior_check hp.1 (fun a ↦ (hp.2.2 a).1) hx
  rw [profile,Pi.sub_apply,Pi.sub_apply,height_eq,Suspend.up,dn,hr,hr] at h
  change position p.bottom (vector V) l ≤ position p.top (vector V) l
  unfold L at hl
  by_cases h₁ : position p.top x l < position p.top x j
  · rw [ite_eq_left h₁] at h
    split_ifs at h <;> linarith only [h,counts_nn U l]
  have he' : l = j := by
    have ht := le_antisymm hl (not_lt.mp h₁)
    have hlj : position p.top x l ∈ piece p.top x l :=
      ⟨le_rfl,lt_add_of_pos_right _ (hx _)⟩
    exact piece_unique hx hlj (ht.symm ▸ (show position p.top x j ∈ piece p.top x j from
      ⟨le_rfl,lt_add_of_pos_right _ (hx _)⟩)) (hp.2.2 l).1 (hp.2.2 j).1
  subst l
  split_ifs at h <;> linarith only [h,one_le hj]

end Barrier

end Riding

end Defect

end PMix.Fixed
