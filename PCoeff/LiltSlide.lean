module

public import PCoeff.LiltTurns

/-! # Transport of success from any full turn to the first strip -/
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


def strip (p : Rows (Fin k)) (x : Fin k → ℝ) (i : Fin k) (g e : ℝ) :=
  Ico (L p x i-g+|e|) (L p x i+|e|)

theorem both (ha : a ∈ piece p.top x i) (hb : a-|s| ∈ piece p.top x i) :
    first s a ∈ piece p.top x i ∧ last s a ∈ piece p.top x i := by
  rcases le_total 0 s with h|h
  · rw [abs_of_nonneg h] at hb
    rw [first,last,max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
    exact ⟨hb,ha⟩
  rw [abs_of_nonpos h] at hb
  rw [first,last,max_eq_right h,max_eq_left (neg_nonneg.mpr h),sub_zero]
  exact ⟨ha,hb⟩

theorem slide (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (hi : p.jump x i = -g) (hg : 0 ≤ g)
    (ha : a ∈ strip p x i g e) (ht : a+n*g < L p x i + x i)
    (hh : a+n*g ∈ good p x f e) : a ∈ good p x f e := by
  induction n with
  | zero => simpa using hh
  | succ n ih =>
    have he : a+n*g = a+(↑(n+1:ℕ):ℝ)*g + -g := by rw [Nat.cast_succ]; ring
    have hl := ha.1
    change L p x i-g+|e| ≤ a at hl
    have hn : g ≤ (↑(n+1:ℕ):ℝ)*g := le_mul_of_one_le_left hg
      (by exact_mod_cast Nat.succ_pos n)
    have h₁ := abs_nonneg e
    obtain ⟨h₂,h₃⟩ := Lilt.both (p:=p) (x:=x) (i:=i) (s:=e)
      (a:=a+(↑(n+1:ℕ):ℝ)*g)
      (show _ ∈ Ico (L p x i) (L p x i + x i) from
        ⟨by linarith only [hl,hn,h₁],ht⟩)
      (show _ ∈ Ico (L p x i) (L p x i+x i) from
        ⟨by linarith only [hl,hn],by linarith only [ht,h₁]⟩)
    refine ih (by linarith only [he,hg,ht]) ?_
    rw [he]
    exact (good_top hp hx h₂ h₃ hi.symm).mp hh

end Lilt
end RankBand
end PMix.Fixed
