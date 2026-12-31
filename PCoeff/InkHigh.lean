module

public import PCoeff.InkMask

/-! # Width to the last active step dominates the common separator -/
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

namespace Ink
variable {F' : ℝ → ℝ} {n : ℕ} {y : Fin k → ℝ} {C D E : List (Fin k)}


theorem LastEdge.high (h : LastEdge U v j) (hn : U.Nodup) (hf : ∀ o, o ∈ U)
    (hx : ∀ o, 0 < x o) (hv : ∑ i, v i = 1) :
    ∑ o, portion U v x j o ≤ position U x j := by
  obtain ⟨A,B,rfl,ha⟩ := h
  have hm : j ∉ A := fun g ↦ hn.disjoint g List.mem_cons_self
  rw [← spanLen_full hn hf, spanLen_append] at hv
  rw [show spanLen (j::B) v = v j + spanLen B v by simp [spanLen], (blank ha).1,add_zero] at hv
  have he : ∀ o ∈ j::B, portion (A++j::B) v x j o = 0 := by
    intro o ho
    rcases List.mem_cons.mp ho with rfl|ho
    · simp [portion]
    have ho' : o ∉ A := fun g ↦ hn.disjoint g (List.mem_cons_of_mem _ ho)
    have h' : o ≠ j := fun e ↦ (List.nodup_cons.mp (List.nodup_append.mp hn).2.1).1 (e ▸ ho)
    have hg : position (A++j::B) v o = 1 := by
      rw [position_out _ _ ho',position,ite_eq_right h',(blank ha).2,add_zero,hv]
    simp [portion,hg]
  rw [← spanLen_full hn hf,spanLen_append,(blank he).1,add_zero,position_at _ _ hm]
  have hle (L : List (Fin k)) (y : Fin k → ℝ) (hy : ∀ i, y i ≤ x i) :
      spanLen L y ≤ spanLen L x := by
    induction L with
    | nil => exact le_rfl
    | cons i L ih =>
      simp only [spanLen,List.map_cons,List.sum_cons] at ih ⊢
      exact add_le_add (hy _) ih
  exact hle _ _ (by intro o; unfold portion; split; exact le_rfl; exact (hx _).le)

theorem separate (hp : p.Valid) (he : height p v = 0) (hv : ∑ i, v i = 1)
    (hx : ∀ o, 0 < x o) (hm : FirstEdge U v i) (hn : LastEdge V v j)
    (hh : (U = p.top ∧ V = p.bottom) ∨ (U = p.bottom ∧ V = p.top))
    (hj : v j = 1) (hi : i ≠ j) :
    position U x i + x i ≤ position V x j := by
  have ht : portion p.top v x j = portion p.bottom v x j := by
    funext o; simp only [portion,sides he]
  rcases hh with ⟨rfl',rfl''⟩|⟨rfl',rfl''⟩ <;> subst U V
  · refine (hm.low hp.1 (fun i ↦ (hp.2.2 i).1) hx hj hi).trans ?_
    rw [ht]
    exact hn.high hp.2.1 (fun i ↦ (hp.2.2 i).2) hx hv
  · refine (hm.low hp.2.1 (fun i ↦ (hp.2.2 i).2) hx hj hi).trans ?_
    rw [← ht]
    exact hn.high hp.1 (fun i ↦ (hp.2.2 i).1) hx hv

end Ink

end Hinge

end Prism
end PMix.Fixed
