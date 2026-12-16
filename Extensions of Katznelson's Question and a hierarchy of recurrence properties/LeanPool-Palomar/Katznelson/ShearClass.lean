module
public import Katznelson.ShearCentral

@[expose] public section
noncomputable section
namespace Katznelson.Steps.Skew
open Function Set Filter Topology

open scoped commutatorElement

theorem survives {k i : ℕ} (hi : i < k) :
    ∃ x ∈ (⊤ : Subgroup (G k)).lowerCentralSeries i, x.t = 0 ∧ x.v ⟨i,hi⟩ ≠ 0 := by
  induction i with
  | zero =>
    exact ⟨⟨fun _ => 1,0⟩,Subgroup.mem_top _,rfl,one_ne_zero⟩
  | succ i ih =>
    obtain ⟨x,hx,ht,hv⟩ := ih (by omega)
    let y : G k := ⟨0,1⟩
    rw [Subgroup.lowerCentralSeries_succ]
    refine ⟨⁅x,y⁆,Subgroup.commutator_mem_commutator hx (Subgroup.mem_top _),?_,?_⟩
    · rw [formula]
    rw [formula]
    simp only [y,ht,A_zero,A_one,Pi.add_apply,Pi.sub_apply,shear,Pi.zero_apply,
      dite_eq_left (Nat.succ_pos i),Nat.add_sub_cancel,sub_self,add_zero]
    exact fun h => hv (by linarith)

theorem exact_class (i : ℕ) :
    (⊤ : Subgroup (G (i+1))).lowerCentralSeries (i+1) = ⊥ ∧
    (⊤ : Subgroup (G (i+1))).lowerCentralSeries i ≠ ⊥ := by
  refine ⟨nil i,fun h => ?_⟩
  obtain ⟨x,hx,_,hv⟩ := survives (Nat.lt_succ_self i)
  rw [h,Subgroup.mem_bot] at hx
  exact hv (by rw [hx];rfl)

end Katznelson.Steps.Skew
end
