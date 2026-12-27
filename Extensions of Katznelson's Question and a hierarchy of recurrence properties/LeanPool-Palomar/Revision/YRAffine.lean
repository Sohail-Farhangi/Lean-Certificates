module
public import Revision.YRPower

/-! Reindexing preserves pairings; a parameter shift acts by Taylor translation. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.RationalPart
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Degree Clock Joining ZeroMean.Realized
variable {Z : Process} {J : Law Z}

theorem shift (h : Stable J) (u p q : Poly) (t : ℤ) (f g : Space Z) :
    ⟪J.copy (u+taylor t p) f,J.copy (u+taylor t q) g⟫ =
      ⟪J.copy p f,J.copy q g⟫ := by
  let L : J.H →ₗᵢ[ℝ] J.H := Lp.compMeasurePreservingₗᵢ ℝ _ (h u t)
  have he (v : Poly) (w : Space Z) : L (J.copy v w) = J.copy (u+taylor t v) w := by
    apply Lp.ext
    refine (Lp.coeFn_compMeasurePreserving _ (h u t)).trans (EventuallyEq.trans ?_
      (J.copy_ae _ _).symm)
    exact (h u t).quasiMeasurePreserving.ae (J.copy_ae v w)
  rw [← he,← he,L.inner_map_map]

theorem moving (J : Law Z) (p : Poly) (t : ℤ) (f : Space Z) :
    J.U (b t) (J.copy p f) = J.copy (taylor t p) f := by
  apply Lp.ext
  refine (J.U_ae _ _).trans (EventuallyEq.trans ?_ (J.copy_ae _ _).symm)
  filter_upwards [(J.seq.mp t).quasiMeasurePreserving.ae (J.copy_ae p f)] with z hz
  exact hz.trans (by simp [Law.seq,slide,b])


end Katznelson.Lifting.Averaging.RationalPart
end
