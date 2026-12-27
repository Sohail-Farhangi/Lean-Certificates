module
public import Revision.ZMPFrame
public import Revision.ZOBound
public import Revision.ZOLimit

/-! In the stationary finite-rank obstruction, every bounded quiet vector is fixed. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.ZeroMean
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
namespace Realized
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
variable {P : Plane} {V : Times}
variable {Y : Base (B.state P.μ)} {H : Acts (B P.μ)} {x y : B P.μ}
variable (L : Tile Y H)
variable (inc : ∀ a : Pair, onAlg P a ∈ H) (hr : ∀ a : Pair, Respect Y (onAlg P a))
include hr inc in
theorem fixed_letter (hv : Windows V) (he : P.ergodic)
    (h : ∀ y ∈ Y.S, Shields (B.state P.μ) (tests P V) y)
    (hx : x ∈ L.space) (hq : Quiet V P x.vec) :
    onAlg P (b 1) x = x := by
  let C := square Y x
  let D (n : ℕ) := square Y (delta x n)
  have hh (n : ℕ) := ae_all_iff.mpr (differences L inc hr hx n)
  have hf (a) := ae_all_iff.mpr (equal_gram L inc hr h hx hq a)
  have hw : ∀ᵐ z ∂P.μ, ∃ v : Pair → EuclideanSpace ℝ L.I,
      (∀ a b', ⟪v a,v b'⟫ = ⟪v (a+b 1),v (b'+b 1)⟫) ∧
      (∀ a, C.rep (P.S a z) = ‖v a‖^2) ∧
      ∀ j a, (D j).rep (P.S a z) = ‖v (a+b j) - v a‖^2 := by
    filter_upwards [ae_all_iff.mpr hf,ae_all_iff.mpr (points L inc hr hx),ae_all_iff.mpr hh]
      with z h1 h2 h3
    exact ⟨frameAt L x z,h1,h2,h3⟩
  obtain ⟨n,c,hn,hc,hs⟩ := Rotate.integral_bound hv he C.meas C.int
    (fun j => (D j).meas) (fun j => (D j).int) hw
  apply B.injective
  rw [toU]
  apply Rotate.conclude hq hn hc (∫ z, C.rep z ∂P.μ)
  intro i
  have hi := hs i
  unfold D at hi
  rwa [cost_int,Nat.cast_succ] at hi
end Realized

end Katznelson.Lifting.Averaging.ZeroMean
end
