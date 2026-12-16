module
public import Katznelson.ShearFix

@[expose] public section
noncomputable section
namespace Katznelson.Steps.Skew
open Function Set Filter Topology

open scoped commutatorElement
variable {k i : ℕ}

theorem formula (x y : G k) :
    ⁅x,y⁆ = ⟨x.v - A y.t x.v + (A x.t y.v - y.v),0⟩ := by
  rw [commutatorElement_def]
  refine G.ext ?_ (by simp)
  simp only [mul_v,mul_t,inv_v,inv_t,map_neg,← A_add,A_zero,
    show x.t+y.t+ -x.t = y.t by abel,add_neg_cancel]
  abel

theorem layer (k i : ℕ) :
    (⊤ : Subgroup (G k)).lowerCentralSeries (i+1) ≤ low k (i+1) := by
  induction i with
  | zero =>
    rw [Subgroup.lowerCentralSeries_succ]
    apply Subgroup.commutator_le.mpr
    intro x _ y _
    rw [formula]
    refine ⟨rfl,fun j hj => ?_⟩
    have hx : Vanish x.v 0 := fun _ h => by omega
    have hy : Vanish y.v 0 := fun _ h => by omega
    simp only [Pi.add_apply,Pi.sub_apply,A_unchanged hx _ j (by omega),
      A_unchanged hy _ j (by omega),sub_self,add_zero]
  | succ i ih =>
    rw [Subgroup.lowerCentralSeries_succ]
    apply Subgroup.commutator_le.mpr
    intro x hx y _
    obtain ⟨ht,hv⟩ := ih hx
    rw [formula]
    refine ⟨rfl,fun j hj => ?_⟩
    simp only [ht,A_zero,Pi.add_apply,Pi.sub_apply,A_unchanged hv _ j (by omega),
      sub_self,Pi.zero_apply,add_zero]

theorem nil (k : ℕ) :
    (⊤ : Subgroup (G (k+1))).lowerCentralSeries (k+1) = ⊥ := by
  refine le_bot_iff.mp ((layer _ _).trans ?_)
  rintro x ⟨hx,hz⟩
  exact G.ext (funext fun j => hz j j.isLt) hx

end Katznelson.Steps.Skew
end
