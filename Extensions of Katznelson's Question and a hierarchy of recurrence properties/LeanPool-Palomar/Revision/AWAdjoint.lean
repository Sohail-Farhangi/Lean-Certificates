module
public import Revision.AWDisk

/-! Koopman translations are isometries. Conjugation and inverse translation give the exact adjoint of each product operator. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Weight Degree Clock
open scoped ComplexConjugate
namespace Walsh
namespace Disk
variable {Z : Process}

theorem rep (f : Disk Z) : (f.vec : Z.Y → ℂ) =ᵐ[Z.μ] f.val := f.sig.ae

theorem unit (f : Disk Z) : ‖f.vec‖ ≤ 1 := by
  have hh : ∀ᵐ x ∂Z.μ, ‖f.vec x‖ ≤ 1 := by
    filter_upwards [f.rep] with x hx
    rw [hx]; exact f.bd _
  simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound zero_le_one hh

theorem ip_bound (a b : Disk Z) : |⟪a.vec,b.vec⟫| ≤ 1 :=
  (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul a.unit b.unit (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

theorem ip (a b : Disk Z) :
    ⟪a.vec,b.vec⟫ = Signal.value Z (b * a.bar).vec := by
  rw [vec,vec,vec,Signal.inner_vec,Signal.read]
  rfl

theorem simultaneous (a b : Disk Z) (n : ℤ) :
    ⟪(a.roll n).vec,(b.roll n).vec⟫ = ⟪a.vec,b.vec⟫ := by
  rw [ip,ip]
  exact Signal.turn_value (b*a.bar).sig n

theorem adjoint (a f g : Disk Z) (t : ℤ) :
    ⟪(a * f.roll t).vec,g.vec⟫ = ⟪f.vec,((a.bar * g).roll (-t)).vec⟫ := by
  rw [← simultaneous f _ t,roll_add,neg_add_cancel]
  have h (l : Disk Z) : l.roll 0 = l := ext fun y => by rw [roll_apply,Z.zero]
  rw [h,ip,ip]
  have hh : g * (a * f.roll t).bar = (a.bar * g) * (f.roll t).bar := by
    apply ext; intro y
    simp only [mul_apply,bar_apply,map_mul]
    ring
  rw [hh]

end Disk
end Walsh

end Katznelson.Lifting.Averaging
end
