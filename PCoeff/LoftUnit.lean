module

public import PCoeff.LoftFlip

/-! # The primitive radical scale of a standard reversal -/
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

namespace Reflected
variable {L R : List (Fin k)} {j : Fin k}


theorem scale (hp : Standard p) (hr : p.bottom = p.top.reverse) :
    ∃ w, Two p w ∧ ∀ v, Suspend.height p v = 0 → position p.top v w = ∑ j, v j := by
  obtain ⟨hp,o,b,L,R,hn,ht,_⟩ := hp
  have he : p.top = (o::L)++[b] := ht
  have hc := hp.1
  have ho := (hp.2.2 o).1
  rw [he] at hc ho
  obtain ⟨w,hw⟩ := next_pos hc ho hn
  have hh (v) (hv : Suspend.height p v = 0) : position p.top v w = ∑ j, v j := by
    have h := step hp hr hv o
    have h₁ := hw v
    rw [← he] at h₁
    rw [h₁,← h]
    simp [ht,position]
  refine ⟨w,?_,hh⟩
  intro v hv i
  rw [hh v hv]
  exact either_val hp hr hv i

theorem mass_sq (hp : p.Valid) (hr : p.bottom = p.top.reverse)
    (hv : Suspend.height p v = 0) (hu : |∑ i, v i| = 1) (i : Fin k) :
    v i * v i = 1 := by
  have hh := step hp hr hv i
  rcases either_val hp hr hv i with he|he
  · rw [he,zero_add,add_zero] at hh
    rw [hh,← sq,← sq_abs,hu,one_pow]
  have hg : v i = -(∑ i, v i) := by linarith only [he,hh]
  rw [hg,neg_mul_neg,← sq,← sq_abs,hu,one_pow]

end Reflected
end Loft
end Relay
end RankBand
end PMix.Fixed
