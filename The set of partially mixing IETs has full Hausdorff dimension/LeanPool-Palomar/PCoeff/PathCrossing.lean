module

public import PCoeff.PathCount
public import PCoeff.KeelTransfer
public import PCoeff.KeelMark

/-! # The offset count increases exactly on a new visit -/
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


namespace PathCost
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [MeasurableEq X] [IsFiniteMeasure μ]

open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}


def enter (l i j : Fin k) : ℝ := if i ≠ l ∧ j = l then 1 else 0

theorem enter_nn (l i j : Fin k) : 0 ≤ enter l i j := by unfold enter; split <;> norm_num

theorem crossing (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (hg : |p.jump x l| ≤ x l) (hd : Keel.Facing β (L p x l) (R p x l))
    (hu : u ∈ Ico 0 (x i)) (hv : v ∈ Ico 0 (x j)) (he : R p x i + u = L p x j + v) :
    Count x l β i j (v-u) (enter l i j) := by
  have ha : R p x i+u ∈ piece p.bottom x i :=
    ⟨le_add_of_nonneg_right hu.1,add_lt_add_right hu.2 _⟩
  have hb : R p x i+u ∈ piece p.top x j := by rw [he]; exact cell_piece hv
  refine ⟨vector (prior i p.bottom)-vector (prior j p.top),
    (vector_grid _).sub (vector_grid _),?_,?_⟩
  · rw [dotProduct_sub,prior_span,prior_span]
    unfold R L at he
    linarith only [he]
  rw [Pi.sub_apply]
  by_cases hi : i = l
  · subst i
    rw [Barrier.prior_check hp.2.1 (fun o ↦ (hp.2.2 o).2) hx,ite_eq_right (lt_irrefl _)]
    by_cases hj : j = l
    · subst j
      rw [Barrier.prior_check hp.1 (fun o ↦ (hp.2.2 o).1) hx,ite_eq_right (lt_irrefl _)]
      simp [enter]
    have h₁ := Keel.side hp.1 (fun o ↦ (hp.2.2 o).1) hx hb hj
    unfold L R at hd he
    unfold R at h₁
    rcases h₁ with ⟨h₂,h₃⟩|⟨h₂,h₃⟩ <;> cases β <;>
      simp [Keel.Facing,flag,enter,hj,h₂] at hd ⊢ <;> linarith only [hd,h₃,hu.1,hu.2]
  by_cases hj : j = l
  · subst j
    rw [Barrier.prior_check hp.1 (fun o ↦ (hp.2.2 o).1) hx,ite_eq_right (lt_irrefl _)]
    have h₁ := Keel.side hp.2.1 (fun o ↦ (hp.2.2 o).2) hx ha hi
    unfold L R at hd he
    unfold R at h₁
    rcases h₁ with ⟨h₂,h₃⟩|⟨h₂,h₃⟩ <;> cases β <;>
      simp [Keel.Facing,flag,enter,Keel.sign,hi,h₂] at hd ⊢ <;> linarith only [hd,h₃,he,hv.1,hv.2]
  rw [Keel.transverse hp hx hg hi hj ha hb]
  simp [flag,hi,hj,enter]

end PathCost
end Riding
end Defect
end PMix.Fixed
