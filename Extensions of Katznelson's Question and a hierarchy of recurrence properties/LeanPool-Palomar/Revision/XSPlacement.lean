module
public import Revision.XSProduct
public import Revision.YPlacement

/-! Proposition 21.1 for honest complex L∞ classes; the identity of representatives holds at almost every point simultaneously for all integer times. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Degree Clock Weight

open _root_.Katznelson.Lifting.Averaging.Positive
theorem printed21_1 {V : Times} (hv : Windows V) {ι : Type} [Fintype ι]
    (Z : ι → Process) (hZ : ∀ i, Host (Z i))
    (k : ι → ℕ) (p : ∀ i, Fin (k i) → Poly) (f : ∀ i, Fin (k i) → Lp ℂ ∞ (Z i).μ) :
    ∃ (F : ∀ i, ℤ → Lp ℂ 2 (Z i).μ) (L : ∀ i, Lp ℂ 2 (Z i).μ),
      (∀ i, ∀ᵐ x ∂(Z i).μ, ∀ n : ℤ,
        F i n x = ∏ j, f i j ((Z i).R ((p i j).eval n) x)) ∧
      (∀ i, Ordinary (F i) (L i)) ∧
      ∀ (a : ℤ) (r : ℕ) (ε : ℝ), 0 < ε →
        ∃ α : Weight, α.On ((a + ·) '' V r) ∧ ∀ i, dist (α.avg (F i)) (L i) < ε := by
  obtain ⟨L,hL,ha⟩ := proposition21_1 hv hZ (fun i => config (p i) (f i))
  exact ⟨fun i => Word.x (config (p i) (f i)),L,
    fun i => ae_all_iff.mpr (config_ae (p i) (f i)),hL,ha⟩

end Katznelson.Lifting.Averaging
end
