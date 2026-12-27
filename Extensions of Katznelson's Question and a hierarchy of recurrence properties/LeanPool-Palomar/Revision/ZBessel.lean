module
public import Revision.ZWork
public import Revision.ZDiverge
public import Revision.ZSquare

/-! A relative Bessel bound: conditionally orthogonal translates have no component in a finite-rank module. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.ZeroMean
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
variable {R : Type} [CommRing R] [Algebra ℝ R] {φ : State R} {Y : Base φ} {H : Acts R}
variable {ι κ : Type} [Fintype ι] [Fintype κ]
namespace Tile
variable (P : Tile Y H)
theorem bessel (z : R) (G : ℕ → Sym R) (hm : ∀ n, G n ∈ H)
    (hr : ∀ n, Respect Y (G n))
    (ho : ∀ i j, i ≠ j → Y.e (G i z * G j z) = 0) :
    P.op z = 0 := by
  apply φ.separate
  rw [P.symm,P.idem,mul_comm]
  apply vanish_of_bessel (∑ i, φ.m (P.u i * P.u i)) _ (φ.m (z*z*Y.e (P.op z * z)))
  intro n t
  have hw (k : ℕ) := P.constant z (hm k) (hr k)
  have ht := φ.bessel_bound P.u (fun i => P.signal (G i z))
    (fun i j hij => P.sig_zero (ho i j hij)) n t
  simpa only [(hw _).1,(hw _).2,Finset.sum_const,Finset.card_range,nsmul_eq_mul] using ht

theorem vanish {z : R} (hz : P.op z = 0) {x : R} (hx : x ∈ P.space) :
    Y.e (z*x) = 0 := by
  apply (Y.trivial_iff _).mpr
  intro c hc
  rw [mul_assoc,mul_comm x,← P.pair z _ (P.overSpace _ hc x hx),hz,zero_mul,map_zero]
end Tile

end Katznelson.Lifting.Averaging.ZeroMean
end
