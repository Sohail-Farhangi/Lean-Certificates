module
public import Revision.XIJet
public import Revision.XIIsolation

/-! At positive weights, extracting the coefficient linear in the second jet separates all ordinary symbols. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial

variable {J : Type} [Fintype J] {g : R} {w : J → ℕ} {c : J → ℚ} {q : J → R} {s : J → Bool}

theorem recover_large (h : ∀ z : Jet ℚ, ∑ j, c j * entry (w j) (q j) (s j) z = 0)
    (x : ℚ) (k : ℕ) (hk : 2 ≤ k) :
    ∑ j, (if s j = false ∧ w j = k then c j * (q j).eval x else 0) = 0 := by
  let a (j : J) := c j *
    (if s j = false then (1 - (w j:ℚ)) * (w j:ℚ) * (q j).eval x else 0)
  have he (t : ℚ) : ∑ j, a j * t ^ (w j - 2) = 0 := by
    simp only [a,mul_assoc (c _),← entry_delta,mul_sub,Finset.sum_sub_distrib,h,sub_self]
  have hv := isolate a (fun j => w j - 2) he (k-2)
  have hc : (1-(k:ℚ)) * (k:ℚ) ≠ 0 := by
    have : 2 ≤ (k:ℚ) := by exact_mod_cast hk
    exact mul_ne_zero (sub_ne_zero.mpr (by linarith)) (by linarith)
  apply (mul_eq_zero.mp (show (1-(k:ℚ)) * (k:ℚ) * _ = 0 from ?_)).resolve_left hc
  rw [Finset.mul_sum]
  refine Eq.trans ?_ hv
  refine Finset.sum_congr rfl ?_
  intro j _
  by_cases e : w j = 0
  · simp [a,e,show 0 ≠ k by omega]
  by_cases b : w j = 1
  · simp [a,b,show 1 ≠ k by omega]
  have iff' : w j - 2 = k - 2 ↔ w j = k := by omega
  by_cases r : w j = k
  · cases hs : s j <;> simp [a,r,hs]
    ring
  simp [iff',r]


end Katznelson.Substitutions
end
