module
public import Revision.ZMCoord
public import Revision.ZMPDistance

/-! Construct the stationary pointwise Gram arrays of a bounded quiet vector in a finite module. -/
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
def frameAt (x : B P.μ) (z : P.X) (a : Pair) := coord L (onAlg P a x) z

include inc hr
theorem points (hx : x ∈ L.space) (a : Pair) : ∀ᵐ z ∂P.μ,
    (square Y x).rep (P.S a z) = ‖frameAt L x z a‖^2 :=
  (moved hr x a).and (coord_norm L (L.move (inc a) _ hx)) |>.mono fun _ h => h.1.trans h.2

theorem differences (hx : x ∈ L.space) (n : ℕ) (a : Pair) :
    ∀ᵐ z ∂P.μ, (square Y (delta x n)).rep (P.S a z) =
      ‖frameAt L x z (a + b n) - frameAt L x z a‖^2 := by
  have hd : delta x n ∈ L.space := L.space.sub_mem (L.move (inc _) _ hx) hx
  filter_upwards [points L inc hr hd a,coord_sub L (onAlg P (a + b n) x)
    (onAlg P a x)] with z he hz
  rw [he]
  unfold frameAt delta
  rw [map_sub,← on_add,hz]

theorem equal_gram (h : ∀ y ∈ Y.S, Shields (B.state P.μ) (tests P V) y)
    (hx : x ∈ L.space) (hq : Quiet V P x.vec) (a c : Pair) :
    ∀ᵐ z ∂P.μ, ⟪frameAt L x z a,frameAt L x z c⟫ =
      ⟪frameAt L x z (a+b 1),frameAt L x z (c+b 1)⟫ := by
  filter_upwards [coord_inner L (L.move (inc a) _ hx) (onAlg P c x),
    coord_inner L (L.move (inc (a+b 1)) _ hx) (onAlg P (c+b 1) x)] with z h1 h2
  rw [stationary hr h hq] at h1
  exact h1.symm.trans h2
end Realized

end Katznelson.Lifting.Averaging.ZeroMean
end
