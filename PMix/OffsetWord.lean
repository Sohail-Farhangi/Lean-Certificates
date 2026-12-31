module

public import PMix.OffsetBands

/-! # Prefix heights of a finite substitution word -/

@[expose] public section
noncomputable section
open Finset
namespace PMix.Offset.Bands

variable {P : Constants} {S r : ℝ} (C : Column P S r)
  (letters : ℕ → Fin P.d)

def keysOf (i : Fin P.d) (n : ℕ) :=
  (range n).filter (fun j ↦ letters j = i)

def prefixHeight (j : ℕ) := ∑ a ∈ range j, C.height (letters a)

theorem prefix_succ (j : ℕ) : prefixHeight C letters (j+1) =
    prefixHeight C letters j + C.height (letters j) := Finset.sum_range_succ _ _

theorem prefix_mono : Monotone (prefixHeight C letters) :=
  monotone_nat_of_le_succ fun j ↦ by
    rw [prefix_succ]
    exact le_add_of_nonneg_right (P.low.le.trans (C.height_low _))

theorem total {n : ℕ} (hcount : ∀ i, C.N i = ((keysOf letters i n).card : ℝ)) :
    prefixHeight C letters n = S * r := by
  rw [C.expand]
  calc
    _ = ∑ j ∈ range n, ∑ i : Fin P.d, if letters j = i then C.height i else 0 := by
      simp [prefixHeight]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcount]
      rfl

def of_letters {n : ℕ} (hcount : ∀ i, C.N i = ((keysOf letters i n).card : ℝ)) :
    Bands C where
  keys i := keysOf letters i n
  count := hcount
  start _ j := prefixHeight C letters j
  low _ j _ := Finset.sum_nonneg fun k _ ↦ P.low.le.trans (C.height_low (letters k))
  high i j hj := by
    obtain ⟨hj,he⟩ := Finset.mem_filter.mp hj
    rw [← he, ← prefix_succ, ← total C letters hcount]
    exact prefix_mono C letters (Finset.mem_range.mp hj)
  unique i j hj k l hl z hx hy := by
    obtain ⟨_,hi⟩ := Finset.mem_filter.mp hj
    obtain ⟨_,hk⟩ := Finset.mem_filter.mp hl
    obtain ⟨hx₀,hx₁⟩ := hx
    obtain ⟨hy₀,hy₁⟩ := hy
    rcases lt_trichotomy j l with h | h | h
    · have hh := prefix_mono C letters (show j+1 ≤ l from h)
      rw [prefix_succ,hi] at hh
      linarith only [hh,hx₁,hy₀]
    · subst l
      exact ⟨hi.symm.trans hk,rfl⟩
    · have hh := prefix_mono C letters (show l+1 ≤ j from h)
      rw [prefix_succ,hk] at hh
      linarith only [hh,hy₁,hx₀]

end PMix.Offset.Bands
