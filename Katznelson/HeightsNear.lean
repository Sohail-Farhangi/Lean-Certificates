module
public import Katznelson.MakePlate
public import Katznelson.PeriodRows
public import Katznelson.LogEntries

@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation.Table
open Finset Classical

/-- Lemma 9.1. Rows are arbitrary real lifts; both the sums and the resulting
heights descend to the stated periods. The W coordinates can be forgotten.
Our moves allow an entire row to be reset even during a main or small move. -/
theorem heights_near {n K D P : ℕ} {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1)
    (hp : 100000*((n:ℝ)+1)*(2*((K:ℝ)+D)+4)/ε < P) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M ≥ M₀, ∀ [NeZero M], ∀ s : Rates n,
    ∃ z : Paint n M P, Small z ∧ 0 ≤ Real.log M ∧
      ∀ j : Fin n, ∃ g : V n M → ℝ, (∀ x y, Same x y → g x = g y) ∧
      ∀ x y d, Region z s K D (Real.sqrt (Real.sqrt M)) j x →
        Region z s K D (Real.sqrt (Real.sqrt M)) j y →
        Move s x y d → |g y - g x - (d j:ℝ)| ≤ ε := by
  rw [← Nat.cast_add] at hp
  obtain ⟨C,hc,hc',hp'⟩ := length_choice hp he he'
  obtain ⟨L,hL⟩ := exists_nat_gt (Real.exp (4*P+1))
  obtain ⟨k,hk⟩ := exists_nat_gt ((K:ℝ)*(8+cost n)+2*cost n)
  let m := 2+k+16*(20*2^n+1)^2
  refine ⟨1+m^8+8*C+n+(2*(K+D)+3)+L,by omega,?_⟩
  intro M hm _ s
  obtain ⟨b,hb,hb',hm'⟩ := choose_base (by omega : m^8 ≤ M)
  have hcost := hk.le.trans (Nat.cast_le.mpr (show k ≤ b by unfold m at hb; omega))
  have hr : (Real.sqrt (Real.sqrt M))^4 ≤ (M:ℝ) := by
    rw [show 4 = 2*2 by rfl,pow_mul,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  obtain ⟨z,hz⟩ := construct s hc he hc' hp' (by omega : 8*C ≤ M) (by omega) (by omega)
    (by unfold m at hb; omega : 2 ≤ b) hb' hm' (by unfold m at hb; omega) hcost
    (by positivity) hr
  obtain ⟨hs,hl⟩ := all_small z (hL.le.trans (Nat.cast_le.mpr (by omega)))
  refine ⟨z,hs,hl,fun j => ?_⟩
  obtain ⟨g,hg⟩ := hz j
  let A := Region z s K D (Real.sqrt (Real.sqrt M)) j
  refine ⟨fun x => g (pick (fiber A x)),fun _ _ h => congrArg g (pick_identical A h),?_⟩
  intro x y d hx hy hd
  exact hg _ _ d (pick_mem hx).1 (pick_mem hy).1 ((pick_mem hx).2.move (pick_mem hy).2 hd)

end Katznelson.FiniteRotation.Table
end
