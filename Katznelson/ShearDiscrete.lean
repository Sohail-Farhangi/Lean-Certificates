module
public import Katznelson.ShearLattice

@[expose] public section
noncomputable section
namespace Katznelson.Steps.Skew
open Function Set Filter Topology

theorem discrete (k : ℕ) : DiscreteTopology (lattice k) := by
  rw [discreteTopology_iff_isOpen_singleton_one]
  let S : Set (G k) := {x | x.t = 0 ∧ ∀ i, |x.v i| < (1:ℝ)/2}
  have ho : IsOpen S := by
    unfold S
    simp only [ofPred_and,ofPred_forall]
    exact ((isOpen_discrete ({0} : Set ℤ)).preimage tc).inter (isOpen_iInter_of_finite
      fun i => isOpen_lt ((continuous_apply i).comp vc).abs continuous_const)
  have hs : ({1} : Set (lattice k)) = Subtype.val ⁻¹' S := by
    ext x
    constructor
    · rintro (rfl : x = 1)
      exact ⟨rfl,fun i => by change |(0:ℝ)| < 1/2; norm_num⟩
    rintro ⟨ht,hx⟩
    refine Subtype.ext (G.ext (funext fun i => ?_) ht)
    have he := (AddCircle.norm_coe_eq_abs_iff 1 (x := x.val.v i) one_ne_zero).mpr
      (by rw [abs_one]; exact (hx i).le)
    have h₀ : (↑(x.val.v i) : UnitAddCircle) = 0 := x.property i
    rw [h₀,norm_zero] at he
    exact abs_eq_zero.mp he.symm
  rw [hs]
  exact ho.preimage continuous_subtype_val

end Katznelson.Steps.Skew
end
