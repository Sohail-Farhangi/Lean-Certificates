module
public import Revision.XVIdeal

/-! The congruence test survives every allowed substitution, even with rational coefficients. -/
@[expose] public section
noncomputable section
namespace Katznelson.Layers
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Substitutions RightGroup Filter

variable {g q f : R} {u : Filter ℤ}

theorem into (hf : Allowed g f) (hq : g ∣ q) : g ∣ q.comp f := by
  obtain ⟨r,rfl⟩ := hq
  rw [Polynomial.mul_comp]
  exact dvd_mul_of_dvd_left hf.into _

theorem at_allowed (hu : Good g u) (hf : Allowed g f) :
    ∀ᶠ n : ℤ in u, f.eval (n:ℚ) = (value f n : ℚ) := by
  filter_upwards [hu.integral (q:=f-Polynomial.X) hf] with n hn
  rw [Polynomial.eval_sub,Polynomial.eval_X,sub_eq_iff_eq_add] at hn
  have e : f.eval (n:ℚ) = ((value (f-Polynomial.X) n + n : ℤ) : ℚ) := by
    rw [Int.cast_add,← hn]
  rw [value, e, Int.floor_intCast]

theorem mapped (hu : Good g u) (hf : Allowed g f) : Good g (u.map (value f)) := by
  intro q hq m hm
  rw [eventually_map]
  filter_upwards [at_allowed hu hf,hu _ (into hf hq) m hm] with n hn h
  rwa [Polynomial.eval_comp,hn] at h

theorem changed (hu : Good g u) (hf : Allowed g f) (q : R) :
    ∀ᶠ n in u, value q (value f n) = value (q.comp f) n := by
  filter_upwards [at_allowed hu hf] with n hn
  change ⌊q.eval (value f n : ℚ)⌋ = ⌊(q.comp f).eval (n:ℚ)⌋
  rw [Polynomial.eval_comp,hn]


end Katznelson.Layers
end
