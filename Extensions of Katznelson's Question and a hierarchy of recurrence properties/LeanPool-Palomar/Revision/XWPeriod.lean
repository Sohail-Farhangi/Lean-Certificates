module
public import Revision.XWStep

/-! A periodic nonzero-step difference of a polynomial phase forces a periodic one-step difference. No division in the target group is used. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.Phase
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MeasureTheory
variable {G : Type} [AddCommGroup G] {f : ℤ → G} {d : ℕ} {h a : ℤ}

theorem first_cycle (hf : FiniteOrder d f) (hh : 0 < h)
    (hp : Cycles (diff f h)) : Cycles (diff f 1) := by
  induction d generalizing f with
  | zero =>
    have hc : Cycles f := ⟨1,one_pos,fun i => (hf _).trans (hf i).symm⟩
    exact cyclic_diff hc 1
  | succ d ih =>
    have he := cyclic_diff hp 1
    rw [commute] at he
    obtain ⟨b,hb,hb'⟩ := ih (hf 1) he
    obtain ⟨m,hm,hm'⟩ := hp
    let a := m*b
    have h1 : Function.Periodic (diff f a) h := (invariant_iff f h a).mp
      (by simpa only [a,mul_comm m b,Int.cast_id] using hm'.int_mul b)
    have h2 : Function.Periodic (diff (diff f 1) a) 1 :=
      (invariant_iff (diff f 1) 1 a).mp (by simpa only [Int.cast_id] using hb'.int_mul m)
    let c := diff (diff f 1) a 0
    have hc : ∀ n, diff (diff f 1) a n = c := one _ h2
    have he' : h • c = 0 := by
      have hr : ∀ n, diff (diff f a) 1 n = c := by
        rw [commute f]
        exact hc
      rw [← scale hr h 0,mul_one]
      exact sub_eq_zero.mpr (h1 0)
    exact ⟨h*a,mul_pos hh (mul_pos hm hb),fun n =>
      sub_eq_zero.mp ((scale hc h n).trans he')⟩


end Katznelson.Lifting.Averaging.Phase
end
