module
public import Covers.Weights

/-! The two output stages and the boundary state sent to the next earlier rank. -/
@[expose] public section
noncomputable section
namespace Katznelson.Answer
open Set Topology Filter Function TopologicalSpace Spin Iris Routing Belief Belief.Law
open scoped Quaternion

variable {S : Set Profile} (t : ℕ) (p : S)

def Y (s : Settings) (x : Ribbon S) (v : Site) :=
  alter (x.lane v) ((conditional t s x).mass (test v))

def V (s : Settings) (x : Ribbon S) (v : Site) :=
  merge (common t) (reset p v s)
    (Iris.cross (before t) (Y t s x v) (pole t p v s))

theorem V_norm (s : Settings) (x : Ribbon S) (v : Site) :
    ‖V t p s x v‖^2 = (profile t p s x).mass (test v) := by
  rw [V,merge_sq,reset_len,cross_sq,pole_len,Y,alter_sq ((conditional t s x).bound _).1
    (bounded t v s x),mul_comm ((conditional t s x).mass _)]
  rfl

def bank (s : Settings) (x : Ribbon S) : Ribbon S :=
  ⟨(profile t p s x,fun v => pad (order t) (pad (lowerAt t) (V t p s x v))),by
    intro v
    exact (pad_sq _ _).trans ((pad_sq _ _).trans (V_norm t p s x v))⟩

def joint (s : Settings) (x : Ribbon S) :=
  merge (lowerAt t) (V t p s x (t,false)) ((rot s.1).val * V t p s x (t,true))

theorem joint_len (s : Settings) (x : Ribbon S) : ‖joint t p s x‖^2 = 1 := by
  rw [joint,merge_sq,norm_mul,Spin.norm,one_mul,V_norm,V_norm]
  have h := (profile t p s x).sum (bit (ask t) false)
  rw [bit_flip] at h
  exact h

def out (s : Settings) (x : Ribbon S) (d : Spin) : Spin :=
  Iris.unit (Iris.cross (order t) (joint t p s x)
    (pad (lowerAt t) (pad (common t) (pad (before t) d.val)))) (by
    rw [cross_sq,joint_len,pad_sq,pad_sq,pad_sq,Spin.norm,one_pow,mul_one])

end Katznelson.Answer
end
