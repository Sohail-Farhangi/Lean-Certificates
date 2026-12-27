module
public import Revision.AJInner
public import Revision.AJTransport

/-! Linear closure of the limiting Gram identity, including transfer of uniform norm bounds. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Degree Clock
open scoped BoundedContinuousFunction ComplexConjugate
namespace Joining
variable {E G : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] {x y z : ℤ → E} {u v w : G}
open Weight

def Linked (x : ℤ → E) (u : G) (y : ℤ → E) (v : G) :=
  Tendsto (fun m => (block m).avg (fun n => ⟪x n,y n⟫)) atTop (𝓝 ⟪u,v⟫)

theorem Linked.symm (h : Linked x u y v) : Linked y v x u := by
  unfold Linked
  rw [show (fun n => ⟪y n,x n⟫) = (fun n => ⟪x n,y n⟫) from funext fun _ => real_inner_comm _ _,
    show ⟪v,u⟫ = ⟪u,v⟫ from real_inner_comm _ _]
  exact h

theorem Linked.sub (h : Linked x u z w) (h' : Linked y v z w) :
    Linked (fun n => x n - y n) (u-v) z w := by
  simp only [Linked,inner_sub_left,Weight.avg_sub]
  exact Tendsto.sub h h'

theorem avg_in (α : Weight) (f : ℤ → E) (a : E) :
    ⟪α.avg f,a⟫ = α.avg (fun i => ⟪f i,a⟫) := by
  simp only [Weight.avg,sum_inner,real_inner_smul_left,smul_eq_mul]

theorem Linked.avg (α : Weight) {x : ℤ → ℤ → E} {u : ℤ → G}
    (h : ∀ i, Linked (x i) (u i) y v) :
    Linked (fun n => α.avg (fun i => x i n)) (α.avg u) y v := by
  simp only [Linked,avg_in,Weight.switch _ α]
  simp only [Weight.avg,smul_eq_mul]
  exact tendsto_finsetSum _ fun i _ => Tendsto.const_mul _ (h (α.t i))

theorem Linked.bound (h : Linked x u x u) {δ : ℝ} (hd : 0 ≤ δ)
    (hh : ∀ n, ‖x n‖ ≤ δ) : ‖u‖ ≤ δ := by
  have ht : ⟪u,u⟫ ≤ δ^2 := by
    apply le_of_tendsto h
    filter_upwards with i
    conv_rhs => rw [← (block i).avg_const (δ^2)]
    apply Weight.monotone
    intro j
    rw [real_inner_self_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (hh _) _
  rw [real_inner_self_eq_norm_sq] at ht
  nlinarith
end Joining

end Katznelson.Lifting.Averaging
end
