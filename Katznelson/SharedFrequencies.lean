module
public import Katznelson.WordConclusion
public import Katznelson.Literal

/-! One common word frequency at all points of the subshift, uniformly over all intervals and all sequences. -/
@[expose] public section
noncomputable section
namespace Katznelson.Paper
open Set MeasureTheory TopologicalSpace Filter Topology


def shared (Y : Binary) : Prop :=
  ∀ F : Finset ℤ, ∀ w : Bits, ∃ d : ℝ, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in atTop, ∀ x : Y.states, ∀ a : ℤ,
      |((hits x.val F w a (n+1)).card : ℝ) / ((n:ℝ)+1) - d| < ε

theorem uniform_over_subshift {Y : Binary} (h : Y.Strict) : shared Y := by
  obtain ⟨μ,_,hu⟩ := h
  intro F w
  refine ⟨∫ z, probe Y F w z ∂(μ : Measure Y.states),fun ε he => ?_⟩
  filter_upwards [uniform_sums hu (probe Y F w) he] with n hn
  intro x a
  have hy := hn (Y.act a x)
  rw [evaluate] at hy
  rw [div_eq_mul_inv,mul_comm]
  exact hy

/-- The observations immediately following Theorem A (p. 4). -/
theorem every_sequence :
    ∃ (R : Set ℕ) (Y : Binary), FourWitness R Y ∧ ChromaticNumber R 4 ∧
      shared Y ∧ ∀ x : Y.states, UniformWord x.val ∧ GapFour (Ones x.val) ∧
        ∀ r ∈ R, (r : ℤ) ∉ Diff (Ones x.val) := by
  obtain ⟨R,Y,h⟩ := bohr_corollary
  have hs := h.2.2.2
  exact ⟨R,Y,h,h.exactly_four,uniform_over_subshift hs.1,fun x =>
    ⟨Y.uniform_word x,Y.gap x hs.2.1,fun _ hr => Y.avoid_diff x hs.2.2 hr
      (Nat.pos_of_ne_zero (fun e => h.1 (e ▸ hr)))⟩⟩

end Katznelson.Paper
end
