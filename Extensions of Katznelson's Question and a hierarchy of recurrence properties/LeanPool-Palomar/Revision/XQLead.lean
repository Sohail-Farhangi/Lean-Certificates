module
public import Revision.XQDigits

/-! Different small nonzero slopes cannot give the same rescaled finite sum. -/
@[expose] public section
noncomputable section
namespace Katznelson.Progression
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Hull Drive RightGroup Polynomial

theorem read_nonzero {B c z : ℤ} (hb : 1 < B.natAbs) (hc : c.natAbs < B.natAbs) (hn : c ≠ 0)
    (k : ℕ) (h : B^(k+1) ∣ c*(B^k*(1+B*z))) : False := by
  obtain ⟨w,hw⟩ := h
  rw [pow_succ] at hw
  have hb' : B ≠ 0 := fun hz => by simp [hz] at hb
  apply hn
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs _ hc
  refine ⟨w-c*z,mul_left_cancel₀ (pow_ne_zero k hb') ?_⟩
  linear_combination hw

def digits (B : ℤ) : Stream' ℤ := fun i => B^i

theorem digit_compare {B c d k l : ℤ} (hb : 1 < B.natAbs) (hc : c.natAbs < B.natAbs)
    (hd : d.natAbs < B.natAbs) (he : (c-d).natAbs < B.natAbs)
    (hn : c ≠ 0) (hm : d ≠ 0)
    (hk : Hindman.FS (digits B) k) (hl : Hindman.FS (digits B) l)
    (h : c*k = d*l) : c = d := by
  obtain ⟨i,_,z,rfl⟩ := first_digit B hk 0 (by intro j; simp; rfl)
  obtain ⟨j,_,w,rfl⟩ := first_digit B hl 0 (by intro j; simp; rfl)
  obtain h'|rfl|h' := lt_trichotomy i j
  · apply (read_nonzero (z:=z) hb hc hn i _).elim
    rw [h]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow B h') _) _
  · have hb' : B ≠ 0 := fun hz => by simp [hz] at hb
    apply sub_eq_zero.mp
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs _ he
    refine ⟨d*w-c*z,mul_left_cancel₀ (pow_ne_zero i hb') ?_⟩
    linear_combination h
  apply (read_nonzero (z:=w) hb hd hm j _).elim
  rw [←h]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow B h') _) _


end Katznelson.Progression
end
