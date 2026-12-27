module
public import Revision.XNRound

/-! Closure of the arithmetic tests under any real polynomial substitution with zero constant coefficient. -/
@[expose] public section
noncomputable section
namespace Katznelson.Revised.PolynomialReturns
open Finset
open Set Filter Topology Function
open TopologicalSpace

open NilBohr Arithmetic NilSystems Polynomial

theorem compose (p : ℝ[X]) (hp : p.eval 0 = 0) (A : SpecialGP) :
    Correctable (fun r => A.eval (p.eval (r:ℝ))) := by
  induction A with
  | atom a i hi =>
    have h := Germ.polynomial Span.one.germ (C a * p^i) (by simp [hp,zero_pow hi.ne'])
    simpa only [SpecialGP.eval,eval_mul,eval_C,eval_pow,mul_one] using h
  | nest a i hi B ih =>
    have h := Germ.polynomial (rounded ih).1 (C a * p^i) (by simp [hp,zero_pow hi.ne'])
    simpa only [SpecialGP.eval,eval_mul,eval_C,eval_pow] using h

theorem natural {S : Set ℕ} (h : S ∈ arithmeticFilter) (p : ℝ[X]) (hp : p.eval 0 = 0) :
    ∀ᶠ r : ℕ in arithmeticFilter, ∀ n : ℕ, 0 < n → p.eval (r:ℝ) = (n:ℝ) → n ∈ S := by
  obtain ⟨m,_,A,ε,he,ha⟩ := mem_arithmeticFilter.mp h
  have hl : ∀ᶠ r : ℕ in arithmeticFilter, ∀ i,
      integerDistance ((A i).eval (p.eval (r:ℝ))) < ε :=
    eventually_all.mpr fun i => (rounded (compose p hp (A i))).2.eventually (gt_mem_nhds he)
  filter_upwards [hl] with r hr n hn hv
  rw [hv] at hr
  exact ha ⟨hn,hr⟩


end Katznelson.Revised.PolynomialReturns
end
