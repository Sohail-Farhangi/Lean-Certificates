module
public import Revision.TAction
public import Revision.Lift

/-! The equivariant sphere map for any token, placed at any one of the levels. -/
@[expose] public section
noncomputable section
namespace Katznelson.Stack
open Finset
open Set TopologicalSpace Filter Topology Function
open Hull Hull.Motion
open CentralShift DualGraph Drive
open scoped Matrix.Norms.L2Operator Tower.Chain


open Spin
variable {n : ℕ}

theorem sign_lift (d : Token) : ∃ m : ℕ, 2 ≤ m ∧ ∃ f : Spin → Pool, Continuous f ∧
    ∀ x, f (rot (root m)*x) = sign d * f x := by
  obtain ⟨m,hm,he⟩ := finite_order d
  let _ : NeZero m := ⟨by omega⟩
  have hh (i : Slot) : ∃ f : Spin → Twin (i.1+2), Continuous f ∧
      ∀ x, f (rot (root m)*x) = sign d i * f x := by
    have hc (x : Twin (i.1+2)) : sign d i * x = x * sign d i := by
      simpa only [Pi.mul_apply,Function.update_self] using!
        congrFun (ctr d (Function.update 1 i x)) i
    have hk : sign d i ^ m = 1 := by simpa using congrFun he i
    have hk₁ : (sign d i).1 ^ m = 1 := by simpa using congrArg Prod.fst hk
    have hk₂ : (sign d i).2 ^ m = 1 := by simpa using congrArg Prod.snd hk
    obtain ⟨a,ha,ha'⟩ := lift_SU (c := (sign d i).1) (fun x => congrArg Prod.fst (hc (x,1))) hk₁
    obtain ⟨b,hb,hb'⟩ := lift_SU (c := (sign d i).2) (fun x => congrArg Prod.snd (hc (1,x))) hk₂
    exact ⟨fun x => (a x,b x),ha.prodMk hb,fun x => Prod.ext (ha' x) (hb' x)⟩
  choose f hf hu using hh
  exact ⟨m,hm,fun x i => f i x,continuous_pi hf,fun x => funext fun i => hu i x⟩

theorem single_cont (i : Fin n) : Continuous (single i) := by
  apply continuous_pi
  intro j
  by_cases h : j = i
  · subst j; simp only [single_same]; exact continuous_id
  simp only [single_other _ h]; exact continuous_const

theorem single_mul (i : Fin n) (a b : Pool) :
    single i (a*b) = single i a * single i b := by
  funext j
  by_cases h : j = i
  · subst j; simp
  simp [single_other _ h]

theorem lifted (i : Fin n) (d : Token) : ∃ W : Drive.Source (Fiber n), W.c = key i d ∧
    ∀ x j, j ≠ i → W.ψ x j = 1 := by
  obtain ⟨m,hm,f,hf,hh⟩ := sign_lift d
  exact ⟨⟨key i d,key_ctr i d,m,hm,single i ∘ f,(single_cont i).comp hf,
    fun x => by simp only [comp_apply,hh,key,single_mul]⟩,rfl,fun _ _ h => single_other _ h⟩

end Katznelson.Stack
end
