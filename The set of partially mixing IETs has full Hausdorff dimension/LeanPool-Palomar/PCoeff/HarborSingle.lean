module

public import PCoeff.HarborError
public import PCoeff.RankAperiodic
public import PCoeff.MosaicPreserves

/-! # A single break cannot preserve a displacement -/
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


variable {A : Set ℝ}

def seam (T : ℝ → ℝ) (A : Set ℝ) (d : ℝ) : Set ℝ :=
  {a | a-d ∉ A ∨ T (a-d) ≠ T a-d}

def single (T : ℝ → ℝ) (G : Set ℝ) (n : ℕ) : Set ℝ :=
  {a | ∃ j < n, T^[j] a ∈ G ∧ ∀ i < n, T^[i] a ∈ G → i = j}

theorem clear (h : ∀ j < n, T^[j] a ∉ seam T A d) :
    T^[n] (a-d) = T^[n] a-d := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',
      ih (fun j hj ↦ h j (by omega))]
    exact of_not_not (fun he ↦ h m m.lt_succ_self (Or.inr he))

theorem single_break (ht : MapsTo T A A) (hi : InjOn T A) (ha : a-d ∈ A)
    (he : T^[n] (a-d) = T^[n] a-d) (h : a ∈ single T (seam T A d) n) : False := by
  obtain ⟨j,hj,hc,hu⟩ := h
  induction n with
  | zero => omega
  | succ m ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply'] at he
    have hm := ht.iterate m ha
    by_cases hjm : m = j
    · subst j
      have hl : T^[m] (a-d) = T^[m] a-d :=
        clear (fun i hit hg ↦ hit.ne (hu i (by omega) hg))
      rw [hl] at he hm
      exact hc.elim (fun h ↦ h hm) (fun h ↦ h he)
    have hn : T^[m] a-d ∈ A ∧ T (T^[m] a-d) = T (T^[m] a)-d := by
      by_contra! hbad
      apply hjm
      apply hu m m.lt_succ_self
      exact or_iff_not_imp_left.mpr (fun h' ↦ hbad (of_not_not h'))
    exact ih (hi hm hn.1 (he.trans hn.2.symm)) (by omega) (fun i h' ↦ hu i (by omega))


end Harbor
end RankBand
end PMix.Fixed
