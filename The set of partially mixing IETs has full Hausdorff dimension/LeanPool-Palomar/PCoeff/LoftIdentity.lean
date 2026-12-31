module

public import PCoeff.LoftSelf
public import PCoeff.LoftSkew

/-! # Self-visit parity as an exact real identity -/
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


namespace Relay
variable {j o h : ℕ} {g v : Fin k → ℝ} {e : ℝ}


namespace Loft
variable {α β : ℝ} {M N : ℕ}

open PMix.Window PMix.Fixed.Absolute.Frame Matrix
variable {w : Fin k} {A : Matrix (Fin k) (Fin k) ℝ}


theorem identity (hp : p.Valid) (hx : ∀ i, 0 < x i) (hd : 0 < d)
    (hi : Function.Injective (fun l : ℕ ↦ (p.iet x)^[l] a))
    (h : follows p x U a (a-d)) :
    (U.length:ℝ) - skewSum p U =
      1 + pay (p.iet x) a d a U.length + 2 * rank (p.iet x) U.length a (a-d) := by
  have ha : Run p x (vector U) U.length d a := ⟨U,h,rfl,rfl⟩
  have he := skew_stat hp hx hi h
  rw [next_rank ha.endpt,band_on (sub_lt_self _ hd) le_rfl] at he
  linarith only [he,self hp hx ha]

def Whole (t : ℝ) : Prop := ∃ u : ℤ, t = u

theorem Whole.add (ht : Whole t) (hs : Whole s) : Whole (t+s) := by
  obtain ⟨i,rfl⟩ := ht
  obtain ⟨j,rfl⟩ := hs
  exact ⟨i+j,by simp⟩

theorem Whole.sub (ht : Whole t) (hs : Whole s) : Whole (t-s) := by
  obtain ⟨i,rfl⟩ := ht
  obtain ⟨j,rfl⟩ := hs
  exact ⟨i-j,by simp⟩

theorem Whole.mul (ht : Whole t) (hs : Whole s) : Whole (t*s) := by
  obtain ⟨i,rfl⟩ := ht
  obtain ⟨j,rfl⟩ := hs
  exact ⟨i*j,by simp⟩

theorem whole_sum {ι : Type*} [Fintype ι] (f : ι → ℝ) (h : ∀ i, Whole (f i)) :
    Whole (∑ i, f i) := by
  choose g hg using h
  exact ⟨∑ i, g i,by simp [hg]⟩

theorem whole_rank (T : ℝ → ℝ) (n : ℕ) (a t : ℝ) : Whole (rank T n a t) := by
  rw [rank,← Fin.sum_univ_eq_sum_range]
  refine whole_sum _ fun i ↦ ?_
  unfold probe
  split
  · exact ⟨1,by simp⟩
  exact ⟨0,by simp⟩

end Loft
end Relay
end RankBand
end PMix.Fixed
