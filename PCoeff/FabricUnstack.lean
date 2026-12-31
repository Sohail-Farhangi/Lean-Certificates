module

public import PCoeff.FabricStack

/-! # Undoing the stack is an exact measurable interval rearrangement -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Fabric
open PMix.Rauzy PMix.Sectors PMix.Zip Suspend
variable {k : ℕ} {p : Rows (Fin k)} {a b i j : Fin k} {x z : Fin k → ℝ}
  {d g t u y : ℝ} {A : List (Fin k)}


theorem stacked_not_last (p : Strip (stackHeight a b z)) : p.val.1 ≠ b := by
  intro he
  have hp := p.property
  rw [he,stackHeight,ite_eq_left rfl] at hp
  exact (lt_irrefl _) (hp.1.trans_lt hp.2)

def unstack (hn : a ≠ b) (hz : ∀ i, 0 < z i) : Strip (stackHeight a b z) ≃ Strip z where
  toFun p := ⟨unstackRaw a b z p.val,unstack_mem p.property⟩
  invFun p := ⟨stackRaw a b z p.val,stack_mem hn hz p.property⟩
  left_inv p := by
    apply Subtype.ext
    change stackRaw a b z (unstackRaw a b z p.val) = p.val
    unfold unstackRaw
    split
    · rename_i h
      simp [stackRaw]
      exact Prod.ext h.1.symm rfl
    simp [stackRaw,stacked_not_last p]
  right_inv p := by
    apply Subtype.ext
    change unstackRaw a b z (stackRaw a b z p.val) = p.val
    unfold stackRaw
    split
    · rename_i h
      simp [unstackRaw,p.property.1]
      exact Prod.ext h.symm rfl
    have he : ¬(p.val.1 = a ∧ z a ≤ p.val.2) := by
      rintro ⟨e,h⟩
      exact p.property.2.not_ge (by rwa [e])
    exact ite_eq_right he

theorem unstack_meas (hn : a ≠ b) (hz : ∀ i, 0 < z i) :
    Measurable (unstack hn hz) := by
  have hm : Measurable (unstackRaw a b z) := by
    exact Measurable.ite ((measurableSet_eq_fun measurable_fst measurable_const).inter
      (measurableSet_le measurable_const measurable_snd))
      (measurable_const.prodMk (measurable_snd.sub measurable_const)) measurable_id
  exact (hm.comp measurable_subtype_coe).subtype_mk

end Fabric

end PMix.Fixed
