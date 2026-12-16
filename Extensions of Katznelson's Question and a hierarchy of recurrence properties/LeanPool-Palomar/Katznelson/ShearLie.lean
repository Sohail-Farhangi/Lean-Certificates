module
public import Katznelson.ShearTopology

@[expose] public section
noncomputable section
namespace Katznelson.Steps.Skew
open Function Set Filter Topology

open scoped Topology Manifold ContDiff

variable {k : ℕ}

def unwrap (k : ℕ) : Multiplicative (V k) ≃ₜ V k where
  toFun x := x.toAdd
  invFun := Multiplicative.ofAdd
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_id
  continuous_invFun := continuous_id

theorem normal_open (k : ℕ) : IsOpenEmbedding (normal k) := by
  have h : IsOpenEmbedding (fun x : V k => (x,(0:ℤ))) := by
    refine ⟨isEmbedding_prodMkLeft 0,?_⟩
    rw [show range (fun x : V k => (x,(0:ℤ))) = Prod.snd ⁻¹' {0} by ext ⟨x,t⟩; simp [eq_comm]]
    exact (isOpen_discrete _).preimage continuous_snd
  exact (chart k).symm.isOpenEmbedding.comp (h.comp (unwrap k).isOpenEmbedding)

theorem lie (k : ℕ) :
    ∃ _ : ChartedSpace (V k) (G k), LieGroup 𝓘(ℝ, V k) ∞ (G k) := by
  apply NilBohr.Malcev.lie_of_open (normal k) (normal_open k).isLocalHomeomorph (unwrap k)
  · exact contDiff_fst.add contDiff_snd
  · exact contDiff_id.neg
  intro g
  let c : Multiplicative (V k) →* Multiplicative (V k) := {
    toFun := fun x => Multiplicative.ofAdd (A g.t x.toAdd)
    map_one' := congrArg Multiplicative.ofAdd (map_zero (A g.t))
    map_mul' := fun x y => congrArg Multiplicative.ofAdd (map_add (A g.t) x.toAdd y.toAdd) }
  exact ⟨c,fun x => (central_formula g x.toAdd).symm,
    (A g.t).toLinearMap.toContinuousLinearMap.contDiff⟩

end Katznelson.Steps.Skew
end
