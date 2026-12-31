module

public import PCoeff.PlantWrites

/-! # Copying finite words from a limiting grouped history -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

open Real Pressure PMix.Tree
open scoped Classical
namespace Plant
variable {α ι : Type} [Fintype ι] {G : Gauge α} {p ε : ℝ} {n : ℕ}

open PMix.Window Beds
variable {W : ℕ → Bundle α} {Y : ℤ → Bundle α} {ξ : ℕ → α} {v : ℕ → ℕ}


def patch (Y : ℤ → Bundle α) (l : ℤ) (n : ℕ) :=
  concat (fun i ↦ Y (l+i)) n

theorem copies (h : LimitAt W v Y) (l : ℤ) (n : ℕ) :
    ∀ᶠ t in atTop, concat (fun i ↦ W (((v t:ℤ)+l).toNat+i)) n = patch Y l n := by
  have he : ∀ᶠ t in atTop, ∀ i : Fin n, W (((v t:ℤ)+(l+i.val)).toNat) = Y (l+i.val) :=
    eventually_all.mpr fun i ↦ h.2 (l+i.val)
  filter_upwards [he,h.1.eventually (eventually_ge_atTop l.natAbs)] with t ht hv
  unfold patch concat
  apply List.flatMap_congr
  intro i hi
  have hi' := ht ⟨i,List.mem_range.mp hi⟩
  have hw : W (((v t:ℤ)+l).toNat+i) = Y (l+i) :=
    (congrArg W (by dsimp; omega)).trans hi'
  exact congrArg (fun w : Bundle α ↦ List.ofFn w.word) hw

theorem recurs (h : LimitAt W v Y) (hw : Writes W ξ) (l : ℤ) (n : ℕ) :
    ∃ᶠ j in atTop, segment ξ j (patch Y l n).length = patch Y l n := by
  refine frequently_atTop.mpr fun m ↦ ?_
  obtain ⟨t,ht,hm⟩ := ((copies h l n).and
    ((translate v h.1 l).eventually (eventually_ge_atTop m))).exists
  refine ⟨_,hm.trans (concat_long W _),?_⟩
  rw [← ht]
  exact (hw.segment _ _).symm

end Plant


end Radial

end PMix.Fixed
