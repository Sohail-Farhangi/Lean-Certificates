module

public import PCoeff.Site

/-! # Weight control for a scheduled segment -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

open Real Pressure
open scoped Classical
variable {ι α : Type} {G : Gauge α} {p : ℝ}

namespace Site
variable {D : ι → Site α} {e : ι → ℝ} {x : Choices D} {l : List ι}


structure Tariff (D : ι → Site α) (G : Gauge α) (p : ℝ) (e : ι → ℝ) : Prop where
  bottom : G.a ≤ p
  nn : ∀ i, 0 ≤ e i
  price : ∀ i a, (D i).R.w a ≤ exp (e i) * G.wt p ((D i).word a)

variable [DecidableEq ι]

def cost (D : ι → Site α) (x : Choices D) (l : List ι) :=
  ∏ i ∈ l.toFinset, (D i).R.w (x i)

theorem cost_nn (D : ι → Site α) (x : Choices D) (l : List ι) :
    0 ≤ cost D x l := Finset.prod_nonneg fun i _ ↦ (D i).R.nn (x i)

theorem Tariff.segment (h : Tariff D G p e) (x : Choices D) (hl : l.Nodup) :
    cost D x l ≤ exp (∑ i ∈ l.toFinset, e i) * G.wt p (run D x l) := by
  induction l with
  | nil =>
    have hh : ∀ w : Word α 0, 1 = G.wt p w := by
      intro w
      simp [Gauge.wt,G.unit]
    have he : 1 = G.wt p (run D x []) := hh _
    rw [← he]
    simp [cost]
  | cons i l ih =>
    obtain ⟨hi,h'⟩ := List.nodup_cons.mp hl
    have hi' : i ∉ l.toFinset := by simpa using hi
    have h₁ := mul_le_mul (h.price i (x i)) (ih h') (cost_nn _ _ _)
      (mul_nonneg (exp_pos _).le (G.wt_pos _ _).le)
    have he : cost D x (i::l) = (D i).R.w (x i) * cost D x l := by
      rw [cost,cost,List.toFinset_cons,Finset.prod_insert hi']
    rw [he,List.toFinset_cons,Finset.sum_insert hi',exp_add]
    refine h₁.trans ?_
    rw [mul_mul_mul_comm]
    exact mul_le_mul_of_nonneg_left (G.wt_lower h.bottom ((D i).word (x i)) (run D x l)) (by positivity)

theorem Tariff.any [Fintype ι] (h : Tariff D G p e) (x : Choices D) (hl : l.Nodup) :
    cost D x l ≤ exp (∑ i, e i) * G.wt p (run D x l) := by
  refine (h.segment x hl).trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_)
    (G.wt_pos _ _).le)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ ↦ h.nn i)

end Site

end Radial

end PMix.Fixed
