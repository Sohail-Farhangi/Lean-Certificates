module
public import Revision.DGPivot
public import Revision.DGClock

/-! Finite products and finite graphs labelled by explicitly central powers. -/
@[expose] public section
noncomputable section
namespace Katznelson.DualGraph
open Finset
open Set TopologicalSpace Filter Topology Function
open FiniteRotation Spin
open CentralShift
open scoped Matrix.Norms.L2Operator


structure Shape where
  ι : Type
  fin : Fintype ι
  width : ι → ℕ

attribute [instance] Shape.fin
abbrev Shape.G (L : Shape) := ∀ i : L.ι, Twin (L.width i + 2)
def Shape.atTick (L : Shape) (t : L.ι → ℕ) : L.G :=
  fun i => pivot (L.width i + 2) ^ t i

theorem Shape.central (L : Shape) (t : L.ι → ℕ) (x : L.G) :
    L.atTick t * x = x * L.atTick t := funext fun _ => central_nat ..

structure Network (q : ℕ) where
  V : Type
  fin : Fintype V
  E : V → V → Prop
  high : High E q
  strict : ∀ a b, E a b → a ≠ b
  L : Shape
  tag : V → L.ι → ℕ

attribute [instance] Network.fin

namespace Network
variable {q : ℕ} (A : Network q)
def label (x : A.V) := A.L.atTick (A.tag x)
def step (a b : A.V) := A.label b * (A.label a)⁻¹

theorem central (a : A.V) (x : A.L.G) : A.label a * x = x * A.label a :=
  A.L.central _ _

end Network

def Good {q : ℕ} (m : ℕ) (A B : Network q) (f : A.L.G × B.L.G → Spin) (δ : ℝ) :=
  ∀ a b, A.E a b → ∀ u v, B.E u v → ∀ x y,
    dist (f (A.step a b * x,B.step u v * y)) (rot (root m)*f (x,y)) < δ

end Katznelson.DualGraph
end
