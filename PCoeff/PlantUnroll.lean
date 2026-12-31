module

public import PCoeff.PlantSeams

/-! # The owner and position of each letter in a bilateral history -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Radial.Plant
open Tape PMix.Window Beds
variable {α : Type} {i j l : ℤ} (Y : ℤ → Bundle α)


theorem far_right (n : ℕ) : (n:ℤ) ≤ seam Y n := by
  rw [seam_nonneg]
  exact_mod_cast concat_long _ _

theorem far_left (n : ℕ) : seam Y (-(n:ℤ)) ≤ -(n:ℤ) := by
  rw [seam_neg,neg_le_neg_iff]
  exact_mod_cast concat_long _ _

theorem seam_owner (t : ℤ) : ∃ i, seam Y i ≤ t ∧ t < seam Y (i+1) := by
  have hb : ∃ j, ∀ i, seam Y i ≤ t → i ≤ j := by
    refine ⟨(t.toNat:ℤ),fun i hi ↦ (seam_strict Y).le_iff_le.mp
      (hi.trans (le_trans ?_ (far_right Y _)))⟩
    omega
  have he : ∃ i, seam Y i ≤ t := ⟨_,(far_left Y (-t).toNat).trans (by omega)⟩
  obtain ⟨i,hi,hm⟩ := Int.exists_greatest_of_bdd hb he
  exact ⟨i,hi,lt_of_not_ge fun h ↦ (show i+1 ≤ i from hm _ h).not_gt (by omega)⟩

def owner (t : ℤ) := (seam_owner Y t).choose

theorem owned (t : ℤ) : seam Y (owner Y t) ≤ t ∧ t < seam Y (owner Y t+1) :=
  (seam_owner Y t).choose_spec

theorem owner_eq (h : seam Y i ≤ l) (h' : l < seam Y (i+1)) : owner Y l = i := by
  have ha := (seam_strict Y).lt_iff_lt.mp (lt_of_le_of_lt (owned Y l).1 h')
  have hb := (seam_strict Y).lt_iff_lt.mp (lt_of_le_of_lt h (owned Y l).2)
  omega

theorem read_exists (t : ℤ) : ∃ i : ℤ, ∃ b : Fin (Y i).len, seam Y i + b = t := by
  have h := owned Y t
  rw [seam_step] at h
  exact ⟨owner Y t,⟨(t - seam Y (owner Y t)).toNat,by omega⟩,by simp only; omega⟩

def unroll (t : ℤ) :=
  let i := (read_exists Y t).choose
  (Y i).word (read_exists Y t).choose_spec.choose

theorem unroll_read (i : ℤ) (b : Fin (Y i).len) :
    unroll Y (seam Y i + b) = (Y i).word b := by
  suffices h : ∀ j : ℤ, ∀ c : Fin (Y j).len, seam Y j + c = seam Y i + b →
      (Y j).word c = (Y i).word b from
    h _ _ (read_exists Y _).choose_spec.choose_spec
  intro j c he
  have hj := owner_eq Y (i:=j) (l:=seam Y i + b) (by omega) (by rw [seam_step]; omega)
  have hi := owner_eq Y (i:=i) (l:=seam Y i + b) (by omega) (by rw [seam_step]; omega)
  have hh : j = i := hj.symm.trans hi
  clear hj hi
  subst j
  rw [show c = b from Fin.ext (by omega)]

end Radial.Plant

end PMix.Fixed
