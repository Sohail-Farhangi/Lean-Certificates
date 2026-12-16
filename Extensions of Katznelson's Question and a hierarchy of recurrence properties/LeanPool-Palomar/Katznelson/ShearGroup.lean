module
public import Katznelson.ShearLinear

@[expose] public section
noncomputable section
namespace Katznelson.Steps.Skew
open Function Set Filter Topology

variable {k : ℕ}

@[ext] structure G (k : ℕ) where
  v : V k
  t : ℤ

instance : One (G k) := ⟨⟨0,0⟩⟩
instance : Mul (G k) := ⟨fun x y => ⟨x.v + A x.t y.v,x.t+y.t⟩⟩
instance : Inv (G k) := ⟨fun x => ⟨-A (-x.t) x.v,-x.t⟩⟩

@[simp] theorem one_v : (1 : G k).v = 0 := rfl
@[simp] theorem one_t : (1 : G k).t = 0 := rfl
@[simp] theorem mul_v (x y : G k) : (x*y).v = x.v + A x.t y.v := rfl
@[simp] theorem mul_t (x y : G k) : (x*y).t = x.t + y.t := rfl
@[simp] theorem inv_v (x : G k) : (x⁻¹).v = -A (-x.t) x.v := rfl
@[simp] theorem inv_t (x : G k) : (x⁻¹).t = -x.t := rfl

instance : Group (G k) where
  mul_assoc x y z := G.ext (by simp [A_add,add_assoc]) (by simp [add_assoc])
  one_mul x := G.ext (by simp) (by simp)
  mul_one x := G.ext (by simp) (by simp)
  inv_mul_cancel x := G.ext (by simp) (by simp)

def pair (k : ℕ) : G k ≃ V k × ℤ :=
  ⟨fun x => (x.v,x.t),fun x => ⟨x.1,x.2⟩,fun _ => rfl,fun _ => rfl⟩

instance : TopologicalSpace (G k) := TopologicalSpace.induced (pair k) inferInstance

def chart (k : ℕ) : G k ≃ₜ V k × ℤ := (pair k).toHomeomorphOfIsInducing ⟨rfl⟩

instance : T2Space (G k) := (chart k).isEmbedding.t2Space
instance : SecondCountableTopology (G k) := (chart k).isEmbedding.secondCountableTopology

theorem vc : Continuous (G.v (k := k)) := (chart k).continuous.fst
theorem tc : Continuous (G.t (k := k)) := (chart k).continuous.snd

end Katznelson.Steps.Skew
end
