module
public import Glasner.Smooth
public import Katznelson.RealWord
public import Katznelson.SimpleTests

/-! The continuous torus word from the new nil-Bohr certificate gives the
real signal directly, with positive shifts. The linear tests are a
special case of the bounded-complexity tests in that construction. -/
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
  obtain ⟨W⟩ := real_word hT hb (d+1) hδ hη
  refine ⟨⟨W.N,W.pos,W.divides,(fun r : ℕ => (r:ℤ)) '' W.S,?_,hit_simple W.hits,
    W.z,W.cont,W.per,W.slow,?_⟩⟩
  · rintro _ ⟨r,hr,rfl⟩
    obtain ⟨h,h₁,h₂⟩ := W.legal r hr
    dsimp only
    refine ⟨by omega,Int.natCast_dvd_natCast.mpr h₁,?_⟩
    rw [Int.cast_natCast,abs_of_nonneg (by positivity)]
    exact_mod_cast h₂
  rintro x _ ⟨r,hr,rfl⟩
  simpa only [Int.cast_natCast] using W.act x r hr

end Katznelson.Glasner
end
