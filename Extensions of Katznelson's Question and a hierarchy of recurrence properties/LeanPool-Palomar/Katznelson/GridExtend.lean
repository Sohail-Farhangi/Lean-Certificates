module
public import Katznelson.GridChart

@[expose] public section
noncomputable section
namespace Katznelson.Flag
open Function Multiplicative NilBohr NilBohr.NilSystems.Components NilBohr.Malcev

variable {n : ℕ} {G : Type} [Group G] [TopologicalSpace G] {Γ : Subgroup G}

variable [IsTopologicalGroup G] [Group.IsNilpotent G]
  {q : G →* Multiplicative ℝ} {σ : Multiplicative ℝ →* G}

def GridChart.extend (hq : Continuous q) (hc : Continuous σ)
    (hs : ∀ t, q (σ t) = t) (hl : σ (ofAdd 1) ∈ Γ)
    (he : ∀ x ∈ Γ, ∃ z : ℤ, (q x).toAdd = z) (d : GridChart (Γ.subgroupOf q.ker) n) :
    GridChart Γ (n+1) := by
  let e := d.e
  let b : G ≃ₜ Vec (n+1) :=
    { toFun := fun x => cons (q x).toAdd (e (Split.project hs x))
      invFun := fun v => σ (ofAdd (v 0)) * (e.symm (tail n v)).val
      left_inv := fun x => by
        change σ (q x) * (e.symm (e (Split.project hs x))).val = x
        simp only [e.symm_apply_apply,Split.project,mul_inv_cancel_left]
      right_inv := fun v => by
        have ht : q (σ (ofAdd (v 0)) * (e.symm (tail n v)).val) = ofAdd (v 0) := by
          rw [map_mul,hs,show q (e.symm _).val = 1 from (e.symm _).property,mul_one]
        have hp : Split.project hs (σ (ofAdd (v 0)) * (e.symm (tail n v)).val) =
            e.symm (tail n v) := by
          apply Subtype.ext
          simp only [Split.project,ht,inv_mul_cancel_left]
        simp only [ht,hp,e.apply_symm_apply]
        funext i
        cases i using Fin.cases <;> rfl
      continuous_toFun := cons_cont (continuous_toAdd.comp hq)
        (e.continuous.comp (Split.project_cont hq hc hs))
      continuous_invFun := (hc.comp (continuous_ofAdd.comp (continuous_apply 0))).mul
        (continuous_subtype_val.comp (e.symm.continuous.comp
          (continuous_pi fun i => continuous_apply i.succ))) }
  refine ⟨b,?_,?_,?_⟩
  · intro x
    change x ∈ Γ ↔ Grid (cons (q x).toAdd (d.e (Split.project hs x)))
    rw [grid_cons,← d.lattice]
    have hm (hz : ∃ z : ℤ, (q x).toAdd = z) : σ (q x) ∈ Γ := by
      obtain ⟨z,hz⟩ := hz
      have hw : q x = (ofAdd 1)^z := by apply toAdd.injective; simp [hz]
      rw [hw,map_zpow]
      exact Γ.zpow_mem hl z
    constructor
    · intro hx
      exact ⟨he x hx,Γ.mul_mem (Γ.inv_mem (hm (he x hx))) hx⟩
    rintro ⟨hz,hx⟩
    change (σ (q x))⁻¹ * x ∈ Γ at hx
    simpa only [mul_inv_cancel_left] using Γ.mul_mem (hm hz) hx
  · have h : Poly (ofAdd : ℝ → Multiplicative ℝ) := by
      refine ⟨2,fun u v t => ?_⟩
      apply toAdd.injective
      simp only [D,toAdd_mul,toAdd_inv,toAdd_ofAdd,toAdd_one]
      abel
    exact ((h.map σ).comp (head n)).mul ((d.back.map q.ker.subtype).comp (tail n))
  · intro A _ f hf i
    cases i using Fin.cases with
    | zero => exact hf.map q
    | succ i => exact d.forward A _ (proj_poly hs hf) i

end Katznelson.Flag
end
