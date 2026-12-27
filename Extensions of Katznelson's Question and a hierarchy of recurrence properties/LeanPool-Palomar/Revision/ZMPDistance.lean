module
public import Revision.ZMPCov

/-! Read off the integrated displacement and its translates from the base algebra. -/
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
def square (Y : Base (B.state P.μ)) (x : B P.μ) := Y.e (x*x)
def delta (x : B P.μ) (n : ℕ) := onAlg P (b n) x - x

theorem cost_int (Y : Base (B.state P.μ)) (x : B P.μ) (n : ℕ) :
    ∫ z, (square Y (delta x n)).rep z ∂P.μ = ‖P.U (b n) x.vec - x.vec‖^2 := by
  have hd : (delta x n).vec = P.U (b n) x.vec - x.vec :=
    ((B.lin P.μ).map_sub _ _).trans (congrArg (· - x.vec) (toU _ _))
  rw [← B.value,square,Y.total,← B.inner,hd,real_inner_self_eq_norm_sq]

theorem moved (hr : ∀ a : Pair, Respect Y (onAlg P a))
    (x : B P.μ) (a : Pair) : ∀ᵐ z ∂P.μ,
    (square Y x).rep (P.S a z) = (square Y (onAlg P a x)).rep z := by
  have he := (along a (square Y x)).symm
  unfold square at *
  rw [(hr a).eqv,map_mul (onAlg P a)] at he
  exact he
end Realized

end Katznelson.Lifting.Averaging.ZeroMean
end
