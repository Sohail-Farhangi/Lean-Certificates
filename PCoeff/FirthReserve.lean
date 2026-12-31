module

public import PCoeff.FjordBound

/-! # A one-unit reserve pays for the unique crossing during a visit -/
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


namespace Firth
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

open Glen

variable {q₁ q₂ q₃ q₄ : X} {γ : Bool} {d₀ : ℝ}

variable {j₁ j₂ : ℤ} {s₂ t₁ t₂ : ℝ}

open Traverse.Bank Chime

open Prism.Hinge.Strand.Gate.Bay
variable {a₁ a₂ δ : ℝ} {j₃ j₄ : ℤ}

open Ferry
variable {a₃ a₄ : ℝ} {n₁ n₂ n₃ : ℕ}

variable {S D I B₀ : Set ℝ} {L₀ : List (Fin k)}


def waiting (p : Rows (Fin k)) (x : Fin k → ℝ) (l i : Fin k) (u : ℝ) : ℝ :=
  if i = l ∧ (if 0 ≤ p.jump x l then u < x l/4 else x l/4+|p.jump x l| ≤ u)
  then 1 else 0

theorem waiting_range (p : Rows (Fin k)) (x : Fin k → ℝ) (l i : Fin k) (u : ℝ) :
    waiting p x l i u ∈ Icc (0:ℝ) 1 := by
  unfold waiting
  split_ifs <;> simp

theorem reserve (he : R p x i+u = L p x j+v) (l : Fin k) :
    waiting p x l j v ≤ enter l i j + waiting p x l i u ∧
      (j = l → v ∈ lane p x l → 1 + waiting p x l j v ≤ enter l i j + waiting p x l i u) := by
  by_cases hj : j = l
  · subst j
    have hb (hv : v ∈ lane p x l) : waiting p x l l v = 0 := by
      by_cases ht : 0 ≤ p.jump x l
      · simp [waiting,ht,hv.1.not_gt]
      simp [waiting,ht,hv.2.not_ge]
    by_cases hi : i = l
    · subst i
      have he' : v = u+p.jump x l := by unfold R L at he; unfold Rows.jump; linarith only [he]
      rw [enter,ite_eq_right (by simp),zero_add]
      constructor
      · unfold waiting
        split_ifs <;> first | norm_num; done | grind
      intro _ hv
      rw [hb hv,add_zero]
      have ha : waiting p x l l u = 1 := by
        rcases le_or_gt 0 (p.jump x l) with h|h
        · have hh := hv.2
          rw [abs_of_nonneg h] at hh
          simp [waiting,h,show u < x l/4 by linarith only [hh,he']]
        simp [waiting,h.not_ge,abs_of_nonpos h.le,show x l/4+ -p.jump x l ≤ u by
          linarith only [hv.1,he']]
      rw [ha]
    rw [enter,ite_eq_left ⟨hi,rfl⟩]
    have h := le_add_of_nonneg_right (a:=(1:ℝ)) (waiting_range p x l i u).1
    exact ⟨(waiting_range ..).2.trans h,fun _ hv ↦ by rw [hb hv,add_zero]; exact h⟩
  have h : waiting p x l j v = 0 := by simp [waiting,hj]
  exact ⟨by rw [h]; exact add_nonneg (enter_nn ..) (waiting_range ..).1,fun he ↦ (hj he).elim⟩

end Firth
end Riding
end Defect
end PMix.Fixed
