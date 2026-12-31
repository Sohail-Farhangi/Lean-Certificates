module

public import PCoeff.RankAperiodic
public import PCoeff.RankRun

/-! # Correction by one reference excursion -/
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


def delta (T : ℝ → ℝ) (h o : ℕ) (a e : ℝ) (y : ℝ) :=
  rank T h a y - rank T o e y

def pay (T : ℝ → ℝ) (e d a : ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range n, band e d (T^[i+1] a)

theorem pay_nn (T : ℝ → ℝ) (hd : 0 ≤ d) (e a : ℝ) (n : ℕ) : 0 ≤ pay T e d a n :=
  Finset.sum_nonneg fun _ _ ↦ band_nn hd _ _

theorem pay_add (T : ℝ → ℝ) (e d a : ℝ) (n m : ℕ) :
    pay T e d a (n+m) = pay T e d a n + pay T e d (T^[n] a) m := by
  rw [pay,Finset.sum_range_add,pay,pay]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Function.iterate_add_apply,show n + i + 1 = i + 1 + n by omega]

theorem balance (hp : p.Valid) (hx : ∀ i, 0 < x i) (hy : y ∈ base x)
    (ha : Run p x f n d a) (he : Run p x v o d e) (hf : p.jump f = p.jump v) :
    delta (p.iet x) n o a e (p.iet x y) + band a d (p.iet x y) =
      delta (p.iet x) n o a e y + band e d (p.iet x y) := by
  obtain ⟨i,hi⟩ := hp.top_cover hy
  rw [hp.iet_apply hx hi,delta,delta]
  change rank (p.iet x) n a (y+p.jump x i) - rank (p.iet x) o e (y+p.jump x i) +
    band a d (y+p.jump x i) = rank (p.iet x) n a y - rank (p.iet x) o e y + band e d (y+p.jump x i)
  linarith only [ha.jump hp hx hi,he.jump hp hx hi,congrFun hf i]

theorem through (hp : p.Valid) (hx : ∀ i, 0 < x i) (hy : y ∈ base x)
    (ha : Run p x f n d a) (he : Run p x v o d e) (hf : p.jump f = p.jump v)
    (hd : 0 ≤ d) (m : ℕ) :
    delta (p.iet x) n o a e ((p.iet x)^[m+1] y) + band a d ((p.iet x)^[m+1] y) ≤
      delta (p.iet x) n o a e y + pay (p.iet x) e d y (m+1) := by
  induction m with
  | zero =>
    simpa [pay] using (balance hp hx hy ha he hf).le
  | succ m ih =>
    obtain ⟨_,_,_,h⟩ := orbit_word hp hx hy (m+1)
    have ht := balance hp hx h ha he hf
    rw [← Function.iterate_succ_apply' (p.iet x)] at ht
    have hl : pay (p.iet x) e d y (m+1+1) =
        pay (p.iet x) e d y (m+1) + band e d ((p.iet x)^[m+1+1] y) := by
      rw [pay,Finset.sum_range_succ,pay]
    linarith only [ht,ih,hl,band_nn hd a ((p.iet x)^[m+1] y)]

end Relay
end RankBand
end PMix.Fixed
