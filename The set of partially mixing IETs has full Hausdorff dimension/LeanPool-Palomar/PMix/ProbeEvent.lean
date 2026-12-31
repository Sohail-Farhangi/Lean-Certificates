module

public import PMix.ProbeMass
public import PMix.UniformMotion

/-! # Event-probe criterion in terms of symmetric differences -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Motion PMix.Sampling
open MeasureTheory Filter PMix.Cascade
open scoped Classical
namespace PMix.Reversal.Chain

variable {n : ℕ} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain x D δ σ h ω)


variable {p q a u : ℕ} {I J : Fin (n+2)}



variable {l : ℕ}



open PMix.Cuts

theorem event_probe {k : ℕ} {π : Equiv.Perm (Fin k)} {y : Row k} (hy : Normalized y)
    {E : Set ℝ} (hm : MeasurableSet E) {ε : ℝ} (he : 0 < ε) (hl : 0 < l)
    {j : ℕ} (hj : (4*ε)^2 < moves (exchange π y) E j)
    (hs : ∀ a < l, moves (exchange π y) E a ≤ ε^2) :
    ε^2/2 ≤ (law (rep π hy) (event E)).real (Motion.window l j ε) := by
  apply mass_test _ _ he hl
  · rw [event_energy hm]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  · by_contra! h
    have hh := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [fail_cost _ _ hm] at hh
    exact hj.not_ge hh
  intro a ha
  by_contra! h
  have hh := pow_lt_pow_left₀ h he.le (show (2:ℕ) ≠ 0 by decide)
  rw [fail_cost _ _ hm] at hh
  exact hh.not_ge (hs a ha)

end PMix.Reversal.Chain
