module
public import Katznelson.Pivot

@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation
open Spin

abbrev Tape (B : ℕ) := {i : ℤ // |i| ≤ (B:ℤ)+2} → Spin

abbrev wheel (B : ℕ) := AddCircle (↑(2*B:ℕ) : ℝ)

def dial (B : ℕ) (x : ℝ) : wheel B := (x : AddCircle _)

theorem dial_onto (B) : Function.Surjective (dial B) := QuotientAddGroup.mk_surjective

theorem tracked_lifts {B : ℕ} {x y x' y' c : ℝ} {e : ℤ}
    (h : |y-x-(e:ℝ)| < c)
    (hx : dial B x' = dial B x) (hy : dial B y' = dial B y) :
    Tracks (2*B) c x' y' e := by
  have hz : dial B (y'-x'-(y-x)) = 0 := by
    unfold dial at *
    simp only [AddCircle.coe_sub,hx,hy,sub_self]
  obtain ⟨j,hj⟩ := (AddCircle.coe_eq_zero_iff (↑(2*B:ℕ):ℝ)).mp hz
  rw [zsmul_eq_mul] at hj
  exact ⟨j,by rw [hj,show y'-x'-(y'-x'-(y-x)+(e:ℝ)) = y-x-e by ring];exact h.le⟩

theorem dial_parameters {m : ℕ} (hm : 2 ≤ m) {ρ : ℝ} (h : 0 < ρ) :
    ∃ (B : ℕ) (S : Scale ρ), 0 < B ∧ m ∣ B ∧ S.P = 2*B := by
  obtain ⟨S⟩ := scale_exists h
  let B := m * S.P
  have hp := S.hp
  have hb : 0 < B := by unfold B; positivity
  have hle : S.P ≤ 2*B := (Nat.le_mul_of_pos_left _ (by omega : 0 < m)).trans (by
    change B ≤ 2*B
    omega)
  exact ⟨B,⟨2*B,by omega,S.ν,S.hn,S.small,S.fine,
    S.long.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hle) S.hn.le)⟩,
    hb,dvd_mul_right _ _,rfl⟩

end Katznelson.FiniteRotation
end
