module

public import PCoeff.HarborShort
public import PCoeff.CutRim

/-! # A failure propagates up to the first visit to the cut strips -/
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

open Prism.Hinge.Strand
variable {A G B : Set ℝ}


theorem propagate (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (ha : a ∈ base x) (hn : a ∉ near p x |s|) (f : Fin k → ℝ) :
    a ∈ good p x f s ↔ p.iet x a ∈ good p x f s := by
  obtain ⟨i,hi⟩ := hp.top_cover ha
  have ht : position p.top x i+|s| ≤ a := not_lt.mp (fun hl ↦ hn (mem_iUnion.mpr ⟨i,hi,hl⟩))
  have hm : first s a ∈ piece p.top x i := by
    refine ⟨?_,(first_le s a).trans_lt hi.2⟩
    rw [first]
    linarith only [ht,max_le (le_abs_self s) (abs_nonneg s)]
  have hm' : last s a ∈ piece p.top x i := by
    refine ⟨?_,(last_le s a).trans_lt hi.2⟩
    rw [last]
    linarith only [ht,max_le (neg_le_abs s) (abs_nonneg s)]
  rw [hp.iet_apply hx hi]
  exact good_top hp hx hm hm' rfl

theorem up_to (hp : p.Valid) (hx : ∀ i, 0 < x i) (ha : a ∈ base x)
    (hg : a ∈ good p x f s) (h : (p.iet x)^[n] a ∈ near p x |s|) :
    ∃ j ≤ n, (p.iet x)^[j] a ∈ good p x f s ∩ near p x |s| := by
  induction n generalizing a with
  | zero => exact ⟨0,le_rfl,hg,h⟩
  | succ n ih =>
    by_cases he : a ∈ near p x |s|
    · exact ⟨0,Nat.zero_le _,hg,he⟩
    rw [Function.iterate_succ_apply] at h
    obtain ⟨j,hj,hj'⟩ := ih (hp.iet_mapsTo hx ha) ((propagate hp hx ha he f).mp hg) h
    exact ⟨j+1,by omega,by rwa [Function.iterate_succ_apply]⟩

end Harbor
end RankBand
end PMix.Fixed
