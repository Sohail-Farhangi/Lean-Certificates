module

public import PCoeff.ClockOpen
public import PCoeff.InkCount
public import PCoeff.EdgeGood
public import PCoeff.EdgeJump

/-! # On an absolute section the entire good set has one iterate -/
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


namespace Harbor
open Traverse Traverse.Region
variable {q r : Rows (Fin k)} {e : Arrow (Fin k)} {M : List (Arrow (Fin k))}
  {y v : Fin k → ℝ} {N : ℕ}


theorem absolute_n (hp : Absolute p) (hf : height p (vector U - f) = 0) :
    (U.length:ℝ) = ∑ i, f i := by
  have h := hp _ hf
  rw [show (∑ i, (vector U - f) i) = ∑ i, vector U i - ∑ i, f i by
    simp only [Pi.sub_apply,Finset.sum_sub_distrib],Prism.Hinge.Ink.total] at h
  exact sub_eq_zero.mp h

theorem shift (hp : Absolute p) (ha : a ∈ good p x f s) :
    ∃ n : ℕ, 0 < n ∧ (n:ℝ) = ∑ i, f i ∧
      (p.iet x)^[n] (first s a) = first s a + s := by
  obtain ⟨U,h₀,hU,hv⟩ := ha.2.2
  exact ⟨U.length,List.length_pos_iff.mpr h₀,absolute_n hp hv,
    (ending hU).trans (diff _ _)⟩

theorem common_step (hp : Absolute p) (hn : (n:ℝ) = ∑ i, f i)
    (ha : a ∈ good p x f s) :
    (p.iet x)^[n] (first s a) = first s a + s := by
  obtain ⟨m,_,hm,h⟩ := shift hp ha
  have he : m = n := by exact_mod_cast hm.trans hn.symm
  rwa [← he]

end Harbor
end RankBand
end PMix.Fixed
