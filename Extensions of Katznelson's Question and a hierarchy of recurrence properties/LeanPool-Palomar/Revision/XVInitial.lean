module
public import Revision.XVIdeal
public import Revision.AYCount

/-! Begin with the filter of common roots along factorial moduli. -/
@[expose] public section
noncomputable section
namespace Katznelson.Layers
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Substitutions RightGroup Filter

open Lifting.Averaging.Positive
open Polynomial

def rational (p : Polynomial ℤ) : R := p.map (Int.castRingHom ℚ)

theorem eval_rat (p : Polynomial ℤ) (n : ℤ) : (rational p).eval (n:ℚ) = ((p.eval n : ℤ):ℚ) := by
  exact (Polynomial.eval_map_apply (Int.castRingHom ℚ) (p:=p) n)

def Root (u : Filter ℤ) (q : R) :=
  ∀ m : ℕ, 0 < m → ∀ᶠ n : ℤ in u, ∃ a : ℤ, q.eval (n:ℚ) = a ∧ (m:ℤ) ∣ a

theorem initial {F : List (Polynomial ℤ)} (h : JointRoot F) :
    ∃ u : Filter ℤ, u.NeBot ∧ ∀ p ∈ F, Root u (rational p) := by
  choose a ha using fun k => h k.factorial (Nat.factorial_pos k)
  refine ⟨atTop.map a,inferInstance,fun p hp m hm => ?_⟩
  rw [eventually_map]
  filter_upwards [eventually_ge_atTop m] with k hk
  exact ⟨_,eval_rat p _,dvd_trans (Int.ofNat_dvd.mpr (Nat.dvd_factorial hm hk)) (ha k p hp)⟩


end Katznelson.Layers
end
