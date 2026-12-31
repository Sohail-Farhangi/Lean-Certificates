module

public import PCoeff.IslandAgree
public import PCoeff.IslandDichotomy

/-! # Identification of finite past words inside a prescribed run -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Islands
open Finset PMix.Window PMix.Fixed.Beds
open scoped Classical
variable {Q P : ℕ → ℕ} {K b n m i j s : ℕ} {β : Type} (Y : ℤ → β)

variable {v : ℕ → ℕ} {f : ℕ → β} {Z : ℤ → β} {t : ℤ}


open PMix.Tree

theorem pullY (T : Layout Q P K) (h : LimitAt (insertAt Y Q P f) v Z)
    (ht : inTail Q P v t) (m : ℕ) :
    ∃ s : ℤ, word (fun j ↦ Z (t-m+j)) m = word (fun j ↦ Y (s-m+j)) m := by
  obtain ⟨n,⟨i,hi,hb⟩,he⟩ := ((ht m).and_eventually (matched h t m)).exists
  let s := (v n:ℤ) + t - mid Q P i
  refine ⟨s,?_⟩
  have ha : ∀ j : ℕ, j < m → Z (t-m+j) = id (Y (s-m+j)) := by
    intro j hj
    have hp := hi.2
    rw [← he j hj,prescribed Y T _ (i:=i) (by unfold On window; omega),id]
    congr 1
    unfold window s; omega
  simpa using agree id (f:=fun j ↦ Z (t-m+j)) (w:=fun j ↦ Y (s-m+j)) ha

end Islands

end PMix.Fixed
