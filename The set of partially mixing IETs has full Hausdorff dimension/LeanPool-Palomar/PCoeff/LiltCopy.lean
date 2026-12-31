module

public import PCoeff.LiltSlide
public import PCoeff.LiltReduce

/-! # Copying a failure from the head strip into the wide column -/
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


theorem copy (hp : p.Valid) (hx : ∀ i, 0 < x i) (hi : p.jump x i = -g)
    (hg : 0 < g) (hw : 4*g ≤ x i) (hs : 4*|s| ≤ x i)
    (he : |e| = |(|s| - n*g)|) (he' : |e| ≤ g/2)
    (hr : Reduces p x f i s (n*g) (min |s| (n*g)) v e)
    (ha : a ∈ strip p x i g e) (hf : a ∉ good p x v e)
    (hm : 1 ≤ m) (hm' : m*g ≤ x i/2)
    (ht : t = a+m*g+min |s| (n*g)) :
    t ∈ piece p.top x i ∧ (first s t ∈ piece p.top x i ∧ last s t ∈ piece p.top x i) ∧
      t ∉ good p x f s := by
  have hl : L p x i-g+|e| ≤ a := ha.1
  have hu : a < L p x i+|e| := ha.2
  have hm₁ := le_mul_of_one_le_left hg.le (show (1:ℝ) ≤ m by exact_mod_cast hm)
  have h₀ : 0 ≤ n*g := by positivity
  have hd := abs_nonneg s
  have h₁ : 0 ≤ min |s| (n*g) := le_min hd h₀
  have h₂ : t < L p x i + x i := by
    linarith only [hu,ht,he',hw,hs,hm',min_le_left |s| ((n:ℝ)*g),hg]
  have h₃ : L p x i + |s| ≤ t ∧ L p x i+n*g ≤ t := by
    rw [he] at hl
    have h₄ := le_abs_self (|s| - n*g)
    have h₅ := neg_le_abs (|s| - n*g)
    rcases le_total |s| ((n:ℝ)*g) with h|h
    · rw [min_eq_left h] at ht
      constructor <;> linarith only [ht,h,h₅,hm₁,hl]
    rw [min_eq_right h] at ht
    constructor <;> linarith only [ht,h,h₄,hm₁,hl]
  have htt : t ∈ piece p.top x i := ⟨(le_add_of_nonneg_right hd).trans h₃.1,h₂⟩
  have htt' : t-|s| ∈ piece p.top x i :=
    ⟨le_sub_iff_add_le.mpr h₃.1,(sub_le_self _ hd).trans_lt h₂⟩
  refine ⟨htt,both htt htt',fun ht' ↦ hf (slide hp hx hi hg.le ha (n:=m) ?_ ?_)⟩
  · linarith only [ht,h₂,h₁]
  have h' := hr _ htt htt' ⟨le_sub_iff_add_le.mpr h₃.2,(sub_le_self _ h₀).trans_lt h₂⟩ ht'
  rwa [ht,add_sub_cancel_right] at h'

end Lilt
end RankBand
end PMix.Fixed
