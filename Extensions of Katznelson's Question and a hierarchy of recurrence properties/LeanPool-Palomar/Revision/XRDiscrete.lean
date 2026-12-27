module
public import Revision.XRAlgebra
public import Revision.YQSuccessor

/-! A compact cover over the given base forces relative discrete spectrum: bounded functions lie in the closed space of finite-module members. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Fibres
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
open Averaging.ZeroMean Averaging.ZeroMean.Realized
variable {Y Z : Process} (q : Levels.Factor Y Z)
open HaarFrames Reduction
theorem discrete (s : BasedStep (Y:=Y) (Z:=Z) q.π) (y : B Y.μ) :
    y.vec ∈ room (members q) := by
  let M := basis (members q)
  let v := y - M.e y
  have he (x) (hx : x ∈ members q) : (B.state Y.μ).m (x*v) = 0 := by
    unfold v
    rw [mul_comm,sub_mul,map_sub,M.tested y x (full_le _ hx),sub_self]
  have hv : v = 0 := by
    obtain ⟨K,_,_,_,_,_,_,ν,_,_,_,a,c,hc⟩ := s
    apply pull_inj c.mp
    rw [map_zero]
    apply tensor_total
    intro z p i
    change (B.state (Z.μ.prod ν)).m
      (fst Z.μ ν z * coord p ν Z i * B.pull c.mp v) = 0
    rw [← pair,lower c q hc]
    exact he _ ((members q).mul_mem (base_member q z)
      (family_mem q (u:=branch c p) (fun n j => ⟨entry a p n j,step_forward c q hc p n j⟩) i))
  rw [show y = M.e y from sub_eq_zero.mp hv]
  exact M.mem y


end Katznelson.Lifting.Fibres
end
