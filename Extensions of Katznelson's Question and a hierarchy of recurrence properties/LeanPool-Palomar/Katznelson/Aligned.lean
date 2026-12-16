module
public import Katznelson.Window

/-! Compare a long name with a fixed shorter prefix, sampled at
one spacer grid. Use the reduced base time to make the comparison
name exactly periodic in the shorter period. -/
@[expose] public section
noncomputable section
namespace Katznelson.Tower
open FiniteRotation Spin
namespace Chain
variable (C : Chain)


def gap (j : ℕ) (l : Fin (C.E j).H.m) : ℤ := (l.val:ℤ)*(C.E j).V.N

theorem gap_le (j : ℕ) (l : Fin (C.E j).H.m) (t : ℤ) (ht : |(t:ℝ)| ≤ (C.A j).T) :
    |((C.gap j l+t:ℤ):ℝ)| ≤ (C.A (j+1)).T := by
  have hh := (C.E j).long
  have he : (l.val + 1)*(C.E j).V.N ≤ (C.A (j+1)).T := by
    rw [C.succ j]
    exact Nat.mul_le_mul_right _ l.isLt
  rw [gap]
  push_cast
  apply (abs_add_le _ _).trans
  rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ l.val*(C.E j).V.N)]
  have hs := ht.trans (Nat.cast_le.mpr hh)
  rw [Nat.add_mul,one_mul] at he
  apply (add_le_add le_rfl hs).trans
  exact_mod_cast he

def time (j : ℕ) (x : ℤ) : ℤ := (C.A j).res x
theorem aligned (j : ℕ) (x : ℤ) (l : Fin (C.E j).H.m) :
    ((C.A j).T:ℤ) ∣ x + C.gap j l - C.time j x := by
  have hd : ((C.A j).T:ℤ) ∣ C.gap j l :=
    dvd_mul_of_dvd_right (by exact_mod_cast (C.E j).V.divides) _
  rw [add_sub_right_comm]
  apply dvd_add _ hd
  have hp := (C.A j).pos
  rw [time,Frame.res,Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity : (↑(C.A j).T:ℤ) ≠ 0)),
      Int.emod_def,sub_sub_cancel]
  exact dvd_mul_right _ _

theorem equal_time (j : ℕ) (x t : ℤ) (l : Fin (C.E j).H.m) (a : ℕ) :
    (C.A j).F a (x + C.gap j l + t) = (C.A j).F a (C.time j x + t) := by
  have h := period_mul ((C.A j).per a) (C.aligned j x l) (C.time j x+t)
  rwa [show C.time j x+t + (x+C.gap j l-C.time j x) = x+C.gap j l+t by ring] at h


def carrier (j : ℕ) (x : ℤ) (w : Spin) := (C.E j).P.P ((C.E j).V.z x) w

theorem compare {j n : ℕ} (hn : j < n) (x : ℤ) :
    ∃ w : Spin, ∀ l : Fin (C.E j).H.m, ∀ h : Spin,
      dist ((C.E j).H.h (x+C.gap j l)) h < (C.E j).δ →
      C.Match j (C.sample n (x+C.gap j l) 1)
        (C.sample j (C.time j x) (C.carrier j x w * h)) := by
  obtain ⟨w,_,hw⟩ := C.freeze (show j+1 ≤ n from hn) x 1
  refine ⟨w,fun l h hh => ⟨?_,?_⟩⟩
  · intro i hi
    exact ((ZMod.intCast_eq_intCast_iff_dvd_sub (C.time j x) (x+C.gap j l) _).mpr
      (dvd_trans (by exact_mod_cast C.nested hi) (C.aligned j x l))).symm
  intro a ha t ht
  have h₁ := hw a (by omega) _ (C.gap_le j l t ht)
  rw [C.succ j,← add_assoc x] at h₁
  have h₂ := (C.E j).freeze ha (x+C.gap j l) w ht
  rw [C.equal_time j x t l a] at h₂
  have h₃ := (C.E j).replace_right ha x (C.time j x+t) w h l hh
  have hh' := (dist_triangle _ _ _).trans (add_le_add h₂ h₃)
  apply ((dist_triangle _ _ _).trans (add_le_add h₁ hh')).trans
  linarith [C.pos n,C.pos (j+1),C.pos j]

end Chain

end Katznelson.Tower
end
