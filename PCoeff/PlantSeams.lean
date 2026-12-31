module

public import PCoeff.PlantCopies
public import PCoeff.Tape

/-! # Integer positions of the seams in a two-sided string of bundles -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Radial.Plant
open Tape PMix.Window Beds
variable {α : Type} {i j l : ℤ} (Y : ℤ → Bundle α)


theorem patch_add (l : ℤ) (m n : ℕ) :
    patch Y l (m+n) = patch Y l m ++ patch Y (l+m) n := by
  unfold patch
  rw [concat_add]
  simp only [Nat.cast_add,add_assoc]

theorem patch_one (l : ℤ) : patch Y l 1 = List.ofFn (Y l).word := by
  change List.ofFn (Y (l+((0:ℕ):ℤ))).word ++ [] = _
  rw [List.append_nil,Nat.cast_zero,add_zero]

theorem patch_zero (l : ℤ) : patch Y l 0 = [] := rfl

def seam (i : ℤ) : ℤ :=
  if 0 ≤ i then (patch Y 0 i.toNat).length else -((patch Y i (-i).toNat).length : ℤ)

theorem seam_zero : seam Y 0 = 0 := rfl

theorem seam_nonneg (n : ℕ) : seam Y n = (patch Y 0 n).length := by simp [seam]

theorem seam_neg (n : ℕ) :
    seam Y (-(n:ℤ)) = -((patch Y (-(n:ℤ)) n).length : ℤ) := by
  rcases n with _|n
  · rfl
  simp only [seam,ite_eq_right (show ¬ (0:ℤ) ≤ -((n+1:ℕ):ℤ) by omega),neg_neg,Int.toNat_natCast]

theorem seam_step (i : ℤ) : seam Y (i+1) = seam Y i + (Y i).len := by
  rcases le_or_gt 0 i with hi|hi
  · obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hi
    rw [← Nat.cast_one (R:=ℤ),← Nat.cast_add,seam_nonneg,seam_nonneg,patch_add,zero_add,
      patch_one,List.length_append,List.length_ofFn,Nat.cast_add]
  obtain ⟨n,hn⟩ : ∃ n : ℕ, i = -((n+1:ℕ):ℤ) := ⟨(-i-1).toNat,by omega⟩
  subst i
  have h : -((n+1:ℕ):ℤ)+1 = -(n:ℤ) := by omega
  rw [h,seam_neg,seam_neg]
  have he := patch_add Y (-((n+1:ℕ):ℤ)) 1 n
  rw [Nat.add_comm 1 n,Nat.cast_one,h,patch_one] at he
  rw [he,List.length_append,List.length_ofFn]
  omega

theorem seams (i : ℤ) (n : ℕ) :
    seam Y (i+n) = seam Y i + (patch Y i n).length := by
  induction n with
  | zero => simp [patch_zero]
  | succ n ih =>
    rw [Nat.cast_succ,← add_assoc,seam_step,ih,patch_add,patch_one,List.length_append,
      List.length_ofFn,Nat.cast_add,add_assoc]

theorem seam_strict : StrictMono (seam Y) :=
  strictMono_int_of_lt_succ fun i ↦ by
    rw [seam_step]
    exact lt_add_of_pos_right _ (by exact_mod_cast (Y i).pos)


end Radial.Plant

end PMix.Fixed
