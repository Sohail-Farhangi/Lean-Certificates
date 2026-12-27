module
public import Revision.Samples

/-! One square block at a time with a summable estimate for the supports and for the coboundaries. -/
@[expose] public section
noncomputable section
namespace Katznelson.Square
open Finset
open Set TopologicalSpace Filter Topology Function MeasureTheory
open scoped NNReal ENNReal


def budget (j : ℕ) := (1/2:ℝ)^j
theorem budget_pos (j) : 0 < budget j := by unfold budget; positivity

structure Fixes (a : Plane) (j : ℕ) (b : ℕ → Torus) (g : C(Torus,ℝ)) : Prop where
  previous : ∀ i < 2^j, g (i^2 • a.1) = 0
  current : ∀ i, 2^j ≤ i → i < 2^(j+1) → (g (i^2 • a.1) : Torus) = b (i^2)
  small : circleLaw {x | g x ≠ 0} ≤ ENNReal.ofReal (budget j)
  step : ∀ x, |g (x+a.1) - g x| ≤ budget j

theorem patch {a : Plane} (ha : Total a) (j : ℕ) (b : ℕ → Torus) :
    ∃ g, Fixes a j b g := by
  let N : ℕ := 2^j
  have hn : 0 < N := by unfold N; positivity
  have he : 2^(j+1) = 2*N := pow_succ' _ _
  obtain ⟨c,hd,hz,hl,hh⟩ := interp hn b
  obtain ⟨w⟩ := window ((2*N)^2) _ ha.distinct _ (ENNReal.ofReal_pos.mpr (budget_pos j))
  let g : C(Torus,ℝ) := ⟨pulse ((2*N)^2) a.1 w.ψ c,pulse_cont ((2*N)^2) a.1 w.cont _⟩
  refine ⟨g,⟨?_,?_,?_,?_⟩⟩
  · intro i hi
    have hi' : i < 2*N := by change i < N at hi; omega
    exact (w.evaluate (Nat.pow_lt_pow_left hi' (by decide : 2 ≠ 0)) c).trans (hz i hi)
  · intro i hi hi'
    rw [he] at hi'
    rw [show g (i^2 • a.1) = c (i^2) from w.evaluate (Nat.pow_lt_pow_left hi' (by decide)) c]
    exact hh i hi hi'
  · refine le_trans (measure_mono ?_) w.small.le
    exact fun x hx => of_not_not fun h => hx (w.small_value c x h)
  intro x
  have h0 : c 0 = 0 := by simpa using hz _ hn
  change |pulse _ _ _ _ _ - pulse _ _ _ _ _| ≤ _
  rw [pulse_diff _ _ _ _ h0 hl]
  have hb : (1:ℝ)/N = budget j := by simp [N,budget]
  exact (w.value_le (c := fun i => c (i+1)-c i) x hd).trans_eq hb

end Katznelson.Square
end
