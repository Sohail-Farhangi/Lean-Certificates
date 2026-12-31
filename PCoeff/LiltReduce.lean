module

public import PCoeff.LiltRemove

/-! # Moving the right endpoint by the shorter of two positive lengths -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace RankBand
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
open scoped Matrix
variable {k n m l : ℕ} {p : Rows (Fin k)} {x z f : Fin k → ℝ} {i j : Fin k}
  {a b c d r s t u v y : ℝ} {T : ℝ → ℝ} {U V : List (Fin k)}

open Prism.Hinge Prism.Hinge.Strand
variable {G : Set ℝ} {A : List (Fin k)}

variable {q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {y X v τ : Fin k → ℝ} {K : ℝ}


namespace Lilt
open Prism Harbor Traverse Traverse.Region PMix.Fixed.Order
variable {M N : ℕ} {g e E : ℝ} {B C : List (Fin k)}


theorem endpoints (t d a : ℝ) :
    first (d-a) (t-min d a) = t-d ∧ last (d-a) (t-min d a) = t-a ∧
    first (a-d) (t-min d a) = t-a ∧ last (a-d) (t-min d a) = t-d := by
  unfold first last
  rcases le_total d a with h|h
  · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h),neg_sub,max_eq_left (sub_nonneg.mpr h),
      neg_sub,max_eq_right (sub_nonpos.mpr h)]
    refine ⟨?_,?_,?_,?_⟩ <;> ring
  rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h),neg_sub,max_eq_right (sub_nonpos.mpr h),
    neg_sub,max_eq_left (sub_nonneg.mpr h)]
  refine ⟨?_,?_,?_,?_⟩ <;> ring

def Reduces (p : Rows (Fin k)) (x f : Fin k → ℝ) (i : Fin k) (s t b : ℝ)
    (v : Fin k → ℝ) (e : ℝ) :=
  ∀ a : ℝ, a ∈ piece p.top x i → a-|s| ∈ piece p.top x i → a-t ∈ piece p.top x i →
    a ∈ good p x f s → a-b ∈ good p x v e

theorem reduce (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (hi : p.jump x i = -g) (hg : 0 < g)
    (he : 0 < |(|s| - n*g)|) (he' : |(|s| - n*g)| ≤ g/2) (f : Fin k → ℝ) :
    ∃ v e, |e| = |(|s| - n*g)| ∧ Reduces p x f i s (n*g) (min |s| (n*g)) v e := by
  have h₀ := piece_subset_base hp.1 (fun j ↦ (hp.2.2 j).1) hx i
  rcases le_total 0 s with h|h
  · rw [abs_of_nonneg h]
    refine ⟨f+vector (List.replicate n i),s-n*g,rfl,?_⟩
    intro a ha hb hc h'
    rw [abs_of_nonneg h] at hb
    have ht := h'.2.2
    rw [first,last,max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero] at ht
    rw [good,Set.mem_ofPred_eq,(endpoints a s (n*g)).1,(endpoints a s (n*g)).2.1]
    exact ⟨h₀ hb,h₀ hc,advance hp hx hi hg.le ha hc ht⟩
  refine ⟨f-vector (List.replicate n i),n*g-|s|,abs_sub_comm ..,?_⟩
  intro a ha hb hc h'
  have ht := h'.2.2
  rw [first,last,max_eq_right h,sub_zero,max_eq_left (neg_nonneg.mpr h),← abs_of_nonpos h] at ht
  rw [good,Set.mem_ofPred_eq,(endpoints a |s| (n*g)).2.2.1,(endpoints a |s| (n*g)).2.2.2]
  refine ⟨h₀ hc,h₀ hb,Lilt.remove hp hx hi hg.le ha hc ?_ ?_ ht⟩
  · linarith only [(abs_le.mp he').1,hg]
  exact fun hh ↦ (abs_pos.mp he) (by linarith only [hh])

end Lilt
end RankBand
end PMix.Fixed
