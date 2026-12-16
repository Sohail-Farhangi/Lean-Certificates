module
public import Glasner.Smooth

/-! The real-variable version of Tower.wave: the interpolation is
continuous, the period is arbitrary, and the indicated shifts are signed. -/
@[expose] public section
noncomputable section
namespace Katznelson.Glasner
open Spin Tower FiniteRotation

structure Signal (T b d : ℕ) (δ η : ℝ) where
  N : ℕ
  pos : 0 < N
  divides : T ∣ N
  S : Set ℤ
  legal : ∀ a ∈ S, a ≠ 0 ∧ (T:ℤ) ∣ a ∧ |(a:ℝ)| < N
  tests : UniformTest d η S
  z : ℝ → Spin
  cont : Continuous z
  per : Function.Periodic z N
  slow : ∀ (x : ℝ) (t : ℤ), |(t:ℝ)| ≤ T → dist (z (x+t)) (z x) < δ
  act : ∀ x : ℝ, ∀ a ∈ S, dist (z (x+a)) (rot (root b)*z x) < δ

theorem signal {T b : ℕ} (hT : 0 < T) (hb : 2 ≤ b) (d : ℕ) {δ η : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) : Nonempty (Signal T b d δ η) := by
  obtain ⟨A,hA⟩ := smooth hb (half_pos hδ)
  let ρ := min (1/2) (η/2)
  have hρ : 0 < ρ := by unfold ρ; positivity
  obtain ⟨Q,hQ,E,f,h0,hp,hf⟩ := finite_rotations (d := d+1) A.order hρ A.pos
  let : NeZero Q := ⟨by omega⟩
  have ht := A.pos
  obtain ⟨D,hD,hd,hb'⟩ := multiple_large T hT
    (show 0 < min (1/8) (A.tol/8) by positivity)
  let S := (fun a : ℤ => (D:ℤ)*a) '' trials E ρ
  let z (x : ℝ) := weave A f (x/(D:ℝ))
  have hd' : (0:ℝ) < D := by positivity
  refine ⟨⟨D*Q,by positivity,dvd_trans hd (dvd_mul_right _ _),S,?_,?_,z,(weave_cont hA f).comp (continuous_id.div_const _),?_,?_,?_⟩⟩
  · rintro _ ⟨a,⟨ha,hb⟩,rfl⟩
    have hne : a ≠ 0 := by rintro rfl; simp [h0] at ha
    refine ⟨mul_ne_zero (by positivity) hne,
      dvd_mul_of_dvd_left (by exact_mod_cast hd) _,?_⟩
    rw [Int.cast_mul,Int.cast_natCast,Nat.cast_mul,abs_mul,abs_of_pos hd']
    apply mul_lt_mul_of_pos_left _ hd'
    exact hb.trans_le (mul_le_of_le_one_left (by positivity)
      ((min_le_left _ _).trans (by norm_num)))
  · intro x
    obtain ⟨a,ha,he⟩ := test hp (fun i => (D:ℤ) • x i)
    refine ⟨_,⟨a,ha,rfl⟩,fun i => ?_⟩
    change ‖((D:ℤ)*a) • x i‖ < η
    rw [mul_comm,mul_smul]
    exact (he i).trans_le (by unfold ρ; linarith [min_le_right ((1:ℝ)/2) (η/2)])
  · intro x
    unfold z
    push_cast
    rw [add_div,mul_div_cancel_left₀ _ hd'.ne',whole_turn]
  · intro x t ht'
    apply lt_of_le_of_lt _ (half_lt_self hδ)
    apply weave_slow
    rw [add_div,add_sub_cancel_left,abs_div,abs_of_pos hd']
    exact (div_le_iff₀ hd').mpr (ht'.trans hb')
  rintro x _ ⟨a,ha,rfl⟩
  unfold z
  push_cast
  rw [add_div,mul_div_cancel_left₀ _ hd'.ne']
  exact (shifted_turn A _ a (fun i => hf _ ha.1 i)).trans_lt (half_lt_self hδ)

end Katznelson.Glasner
end
