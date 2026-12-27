module
public import Revision.AVanish

/-! The component detected by any intertwining factor and the orthogonal terms both test the required equality. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
namespace Powers
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (U : Powers E) {V : Times}

def Handles (V : Times) (z : E) :=
  ∀ x, U.Calm V x → ⟪z,U.A 1 x - x⟫ = 0

variable {U}
theorem Handles.add {a c : E} (ha : U.Handles V a) (hc : U.Handles V c) :
    U.Handles V (a+c) := by
  intro x hx
  rw [inner_add_left,ha _ hx,hc _ hx,zero_add]

theorem Calm.diff {x : E} (hx : U.Calm V x) : U.Calm V (U.A 1 x - x) := by
  intro n hn
  have ht := (((U.A 1).continuous.tendsto _).comp (hx n hn)).sub (hx n hn)
  refine ht.congr' (Eventually.of_forall fun i => ?_)
  simp only [Function.comp_apply,map_sub,← U.add]
  rw [add_comm 1]

theorem Gone.handles (hv : Windows V) {z : E} (hz : U.Gone z) : U.Handles V z :=
  fun _ hx => U.eliminate hv hx.diff hz

variable [CompleteSpace E] [CompleteSpace F] {T : Powers F}

theorem Handles.factor (hd : T.Detects V) (A : F →L[ℝ] E)
    (ha : ∀ i x, A (T.A i x) = U.A i (A x)) (x : F) :
    U.Handles V (A x) := by
  have he (n : ℤ) (y : E) :
      ContinuousLinearMap.adjoint A (U.A n y) = T.A n (ContinuousLinearMap.adjoint A y) := by
    apply ext_inner_right ℝ
    intro z
    rw [ContinuousLinearMap.adjoint_inner_left,
        ← (T.A (-n)).inner_map_map (T.A n _) z,← T.add,neg_add_cancel,T.zero,
        ContinuousLinearMap.adjoint_inner_left,ha,← (U.A (-n)).inner_map_map (U.A n _) _,
        ← U.add,neg_add_cancel,U.zero]
  intro y hy
  have hh := hd (ContinuousLinearMap.adjoint A y) (fun n hn => by
    simpa only [comp_def,he] using ((ContinuousLinearMap.adjoint A).continuous.tendsto _).comp
      (hy n hn))
  rw [← ContinuousLinearMap.adjoint_inner_right,map_sub,he,(T.mem _).mp hh,sub_self,inner_zero_right]

end Powers

end Katznelson.Lifting.Averaging
end
