module
public import Katznelson.Codes
public import Katznelson.Subordination

@[expose] public section
noncomputable section
namespace Katznelson.Flag
open Function Multiplicative NilBohr NilBohr.NilSystems NilBohr.NilSystems.Components NilBohr.Alweiss

open scoped Topology Manifold ContDiff
open NilBohr.Malcev

abbrev Selection := Code × ℕ × ℕ × ℕ

def select (i : Selection) : Test := i.1.test i.2.1 i.2.2.1 i.2.2.2

/-- Reducing a concrete return problem to one of the coded families.
The parameter may depend on the given translation. -/
theorem refinement (M : Nilrotation) (g : M.G)
    {U : Set (M.G ⧸ M.Γ)} (ho : IsOpen U) (hu : (g : M.G ⧸ M.Γ) ∈ U) :
    ∃ i : Selection, ∃ x : (select i).K,
      ∀ r ∈ (select i).times x, (↑(M.g^r*g) : M.G ⧸ M.Γ) ∈ U := by
  let : IsTopologicalGroup M.G := topologicalGroup_of_lieGroup 𝓘(ℝ, M.E) ∞
  obtain ⟨q,hq,D,u,T,hv,_⟩ := affine_model M (g⁻¹*M.g*g)
  let W : View D.n := ⟨M,D,D.c⟩
  obtain ⟨k,s,hw⟩ := W.table
  let c : Code := ⟨⟨D.n,k,s⟩,W,hw⟩
  let V := c.sample
  let A := (fun y : M.G ⧸ M.Γ => g • y) ⁻¹' U
  have hA : IsOpen A := ho.preimage (continuous_const_smul _)
  have hm : origin M ∈ A := by
    change (↑(g*1) : M.G ⧸ M.Γ) ∈ U
    rwa [mul_one]
  obtain ⟨j,hj⟩ := View.subordinate c.fits hw (U := A) hA hm
  let w := (View.bridge V W).symm u
  obtain ⟨R,hR⟩ := exists_nat_gt ‖V.C.e w‖
  have hR' : V.C.e w ∈ Metric.closedBall 0 (R:ℝ) :=
    Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hR.le)
  refine ⟨(c,q-1,R,j),⟨V.C.e w,hR'⟩,?_⟩
  rintro _ ⟨t,_,ht,rfl⟩
  change (↑((V.D.p (V.C.e.symm (V.C.e w)) * V.D.b)^t) : V.M.G ⧸ V.M.Γ) ∈
    ball V.M (1/((j:ℝ)+1)) at ht
  rw [V.C.e.symm_apply_apply] at ht
  have h := hj w t ht
  have he : View.bridge V W w = u := (View.bridge V W).apply_symm_apply _
  change (↑((D.p (View.bridge V W w) * D.b)^t) : M.G ⧸ M.Γ) ∈ A at h
  rw [he,hv,← pow_mul] at h
  change (↑(g * (g⁻¹ * M.g * g)^(q*t)) : M.G ⧸ M.Γ) ∈ U at h
  change (↑(M.g^((q-1+1)*t)*g) : M.G ⧸ M.Γ) ∈ U
  have eq (n : ℕ) : g * (g⁻¹ * M.g * g)^n = M.g^n * g := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,← mul_assoc,ih,pow_succ]; group
  rw [Nat.sub_add_cancel hq,← eq]
  exact h

end Katznelson.Flag
end
