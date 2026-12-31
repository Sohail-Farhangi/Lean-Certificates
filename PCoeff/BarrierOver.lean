module

public import PCoeff.BarrierNonneg

/-! # A lower bound on the bottom start of a visited letter -/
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


theorem below (hp : p.Valid) (hx : ∀ i, 0 < x i) (hn : n ∈ V)
    (he : R p (vector V) l ≤ 0) (hl : l ≠ n) : R p x l < R p x n := by
  by_contra! hh
  rcases lt_or_eq_of_le hh with h|h
  · exact he.not_gt (starts hp.2.1 (fun i ↦ (hp.2.2 i).2) hx (counts_nn _) (Arc.hit _ hn) h)
  have hm : R p x l ∈ piece p.bottom x l := ⟨le_rfl,lt_add_of_pos_right _ (hx _)⟩
  have hm' : R p x n ∈ piece p.bottom x n := ⟨le_rfl,lt_add_of_pos_right _ (hx _)⟩
  rw [h] at hm'
  exact hl (piece_unique hx hm hm' (hp.2.2 l).2 (hp.2.2 n).2)

theorem over (hp : p.Valid) (hx : ∀ i, 0 < x i) (hn : n ∈ V)
    (he : ∀ l, L p x l ≤ L p x h → R p (vector V) l ≤ 0)
    (hm : L p x h ≤ L p x n) :
    L p x h + (if h = n then 0 else x h) ≤ R p x n := by
  let g : Fin k → ℝ := if h = n then 0 else Pi.single h (1 : ℝ)
  have hg : x ⬝ᵥ g = if h = n then 0 else x h := by
    unfold g
    split <;> simp
  unfold L R
  rw [← hg,← prior_span,← prior_span,← dotProduct_add]
  apply Finset.sum_le_sum
  intro a _
  apply mul_le_mul_of_nonneg_left _ (hx a).le
  rw [Pi.add_apply,prior_check hp.1 (fun i ↦ (hp.2.2 i).1) hx,
      prior_check hp.2.1 (fun i ↦ (hp.2.2 i).2) hx]
  by_cases ha : a = h
  · subst a
    by_cases hb : h = n
    · subst n
      simp [g]
    have h' : position p.bottom x h < position p.bottom x n :=
      below hp hx hn (he _ le_rfl) hb
    simp [g,hb,h']
  have hz : g a = 0 := by unfold g; split <;> simp [ha]
  rw [hz,add_zero]
  split
  next hh =>
    have hb : a ≠ n := by intro hf; subst a; exact hm.not_gt hh
    exact le_of_eq (ite_eq_left (below hp hx hn (he _ hh.le) hb)).symm
  split <;> norm_num

end Barrier

end Riding

end Defect

end PMix.Fixed
