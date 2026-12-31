module

public import PCoeff.IslandLate

/-! # Every infinite limiting history has a homogeneous past after a shift -/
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


theorem dichotomy (T : Layout Q P K) (hv : Tendsto v atTop atTop) :
    ∃ t, freeTail Q P v t ∨ inTail Q P v t := by
  by_cases h : ∀ t : ℤ, ∀ᶠ n : ℕ in atTop, Vacant Q P ((v n:ℤ)+t).toNat
  · exact ⟨0,Or.inl (ordinaryTail hv h)⟩
  obtain ⟨t,ht⟩ := not_forall.mp h
  have hf : ∃ᶠ n : ℕ in atTop, ∃ i, On Q P i ((v n:ℤ)+t).toNat := ht
  by_cases he : inTail Q P v t
  · exact ⟨t,Or.inr he⟩
  obtain ⟨d,hd⟩ := not_forall.mp he
  refine ⟨t-d,Or.inl fun m ↦ ?_⟩
  refine (hf.and_eventually ((not_frequently.mp hd).and
    (((translate v hv t).eventually (late T (m+d))).and
      (hv.eventually (eventually_ge_atTop (t.natAbs+d+m)))))).mono ?_
  rintro n ⟨⟨i,hi⟩,hn,hl,hv'⟩ j hj
  have ha := hl i hi
  have hs : ¬ P i + d ≤ ((v n:ℤ)+t).toNat := fun h ↦ hn ⟨i,hi,h⟩
  have hp := hi.1
  unfold window
  exact before T (i:=i) (by omega) (by omega)

end Islands

end PMix.Fixed
