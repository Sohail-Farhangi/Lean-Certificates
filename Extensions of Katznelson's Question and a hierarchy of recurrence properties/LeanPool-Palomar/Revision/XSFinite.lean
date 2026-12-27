module
public import Revision.XSNormalized

/-! Proposition 21.1 in the paper's displayed form. Repetitions of the times have been removed and the ordinary limit is explicitly indexed from 1 to M. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Degree Clock Weight

open Katznelson.Lifting.Averaging.Positive

theorem finite_weight_21_1 {V : Times} (hv : Windows V) {ι : Type} [Fintype ι]
    (Z : ι → Process) (hZ : ∀ i, Host (Z i))
    (k : ι → ℕ) (p : ∀ i, Fin (k i) → Poly) (f : ∀ i, Fin (k i) → Lp ℂ ∞ (Z i).μ) :
    ∃ (F : ∀ i, ℤ → Lp ℂ 2 (Z i).μ) (L : ∀ i, Lp ℂ 2 (Z i).μ),
      (∀ i, ∀ᵐ x ∂(Z i).μ, ∀ n : ℤ,
        F i n x = ∏ j, f i j ((Z i).R ((p i j).eval n) x)) ∧
      (∀ i, Tendsto (fun M : ℕ => (M:ℝ)⁻¹ • ∑ j ∈ Finset.range M, F i ((j:ℤ)+1))
        atTop (𝓝 (L i))) ∧
      ∀ (a : ℤ) (r : ℕ) (ε : ℝ), 0 < ε →
        ∃ (S : Finset ℤ) (w : ℤ → ℝ), ↑S ⊆ (a + ·) '' V r ∧ (∀ t, 0 ≤ w t) ∧
          (∀ t ∉ S, w t = 0) ∧ (∑ t ∈ S, w t) = 1 ∧
          ∀ i, ‖(∑ t ∈ S, w t • F i t) - L i‖ < ε := by
  obtain ⟨F,L,hf,hl,h⟩ := printed21_1 hv Z hZ k p f
  refine ⟨F,L,hf,fun i => (hl i).display,?_⟩
  intro a r ε he
  obtain ⟨α,ha,hs⟩ := h a r ε he
  refine ⟨α.sites,α.coeff,α.supported ha,α.nonneg,α.outside,α.sum_coeff,fun i => ?_⟩
  rw [α.as_sum (F i),← dist_eq_norm]
  exact hs i

end Katznelson.Lifting.Averaging
end
