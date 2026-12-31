module

public import PCoeff.RelayPay

/-! # Telescope a charge between visits with a bounded endpoint error -/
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


open scoped Classical
variable {G : Set ℝ} {P : ℝ → ℝ} {K : ℝ}

def Account (G : Set ℝ) (T : ℝ → ℝ) (P : ℝ → ℝ) (e d : ℝ) :=
  ∀ a ∈ G, ∀ n : ℕ, T^[n+1] a ∈ G → P (T^[n+1] a) + 1 ≤ P a + pay T e d a (n+1)

def count (G : Set ℝ) (T : ℝ → ℝ) (a : ℝ) (m : ℕ) :=
  ∑ i ∈ Finset.range m, G.indicator (fun _ ↦ (1:ℝ)) (T^[i] a)

theorem advance (G : Set ℝ) (T : ℝ → ℝ) (a : ℝ) (m : ℕ) :
    count G T a (m+1) = G.indicator (fun _ ↦ (1:ℝ)) a + count G T (T a) m := by
  rw [count,Finset.sum_range_succ',count,add_comm]
  simp only [Function.iterate_zero_apply,Function.iterate_succ_apply]

theorem Account.credit (hA : Account G T P e d) (hd : 0 ≤ d)
    (hl : ∀ a ∈ G, -K ≤ P a) (hm : -K-1 ≤ r)
    (hr : ∀ i < m, T^[i] a ∈ G → P (T^[i] a) ≤ r + pay T e d a i) :
    count G T a m ≤ pay T e d a m + r + K + 1 := by
  induction m generalizing a r with
  | zero =>
    simp only [count,pay,Finset.range_zero,Finset.sum_empty]
    linarith only [hm]
  | succ m ih =>
    have h₀ := pay_nn T hd e a 1
    have hs (j) : pay T e d a (j+1) = pay T e d a 1 + pay T e d (T a) j := by
      simpa only [Nat.add_comm 1 j,Function.iterate_one] using pay_add T e d a 1 j
    rw [advance,hs]
    by_cases ha : a ∈ G
    · rw [Set.indicator_of_mem ha]
      have hh : P a ≤ r := by simpa [pay] using hr 0 (by omega) ha
      have ht := ih (a:=T a) (r:=P a+pay T e d a 1-1) (by linarith only [hl a ha,h₀])
        (fun i _ hi ↦ by
          rw [← Function.iterate_succ_apply] at hi ⊢
          have hj := hA a ha i hi
          rw [hs] at hj
          linarith only [hj])
      linarith only [ht,hh]
    rw [Set.indicator_of_notMem ha,zero_add]
    have ht := ih (a:=T a) (r:=r+pay T e d a 1) (by linarith only [hm,h₀])
      (fun i hi h ↦ by
        rw [← Function.iterate_succ_apply] at h ⊢
        have hj := hr (i+1) (by omega) h
        rw [hs] at hj
        linarith only [hj])
    linarith only [ht]

end Relay
end RankBand
end PMix.Fixed
