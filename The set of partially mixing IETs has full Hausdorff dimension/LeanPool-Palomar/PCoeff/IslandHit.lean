module

public import PCoeff.IslandDetection
public import PCoeff.LineageFit

/-! # Restricting hits to smaller thresholds and longer observation windows -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Islands
open Finset PMix.Window PMix.Fixed.Beds
open scoped Classical
variable {Q P : ℕ → ℕ} {K b n m i j s : ℕ} {β : Type} (Y : ℤ → β)

open PMix.Tree PMix.Window.Mixed PMix.Wedge PMix.Lineage Matrix Real
open scoped Matrix
variable {k : ℕ} {A : β → Square k} {h : Row k} {δ a η t : ℝ}
    {ω : ℕ → β} {D : Settings A} {H : ℕ → Row k}


theorem inc_hits (H : ℕ → Row k) (t : ℝ) (b : ℕ) {r : ℝ}
    (he : r ≤ η) (hm : m ≤ n) :
    (hits H η t b m).card ≤ (hits H r t b n).card := by
  apply Finset.card_le_card
  intro j hj
  obtain ⟨hj,ha⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨range_mono hm hj,fun z hz ↦ he.trans_lt (ha z hz)⟩

theorem no_forced (T : Layout Q P K) (hb : b + m ≤ P i)
    (hg : P i ≤ b + gap Q K i) (ha : 0 < a) :
    sparse (plan Y Q P) a b m := by
  rw [thin_iff]
  have hh : occupied Q P b m = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro j hj
    obtain ⟨hj,he⟩ := mem_occ.mp hj
    exact before T (i:=i) (j:=b+j) (by omega) (by omega) he
  rw [hh,Finset.card_empty,Nat.cast_zero]
  positivity

end Islands

end PMix.Fixed
