module
public import Katznelson.OrbitGroup

/-! Bohr recurrence is exactly recurrence for finite-dimensional torus rotations restricted to the orbit closure, hence is implied by the one-measure test. -/
@[expose] public section
noncomputable section
namespace Katznelson.Rotations
open Set TopologicalSpace Filter Topology MeasureTheory
open scoped BoundedContinuousFunction


variable {R : Set ℕ} {d : ℕ}

def Test (R : Set ℕ) : Prop :=
  ∀ d : ℕ, 0 < d → ∀ a : Fin d → Torus, (byStep (generator a)).Recurrent R

theorem tr_one (h : TRn 1 R) : Test R := by
  intro k _ a
  let _ : CompactSpace (carrier a) := compact a
  exact h (byStep (generator a)) (dense_minimal (generates a)) (one_boundary (generates a))

theorem proj_step (a : Fin d → Torus) (n : ℕ) (x : carrier a) :
    ((byStep (generator a)) n x).val = n • a + x.val := by
  change (((n : ℤ) • generator a + x : carrier a)).val = _
  rw [AddSubgroup.coe_add,AddSubgroup.coe_zsmul, natCast_zsmul]
  rfl

theorem from_test (h : Test R) : Bohr R := by
  intro k hk ε he a
  let U := {x : carrier a | ‖x.val‖ < ε/2}
  have hU : IsOpen U := isOpen_lt continuous_subtype_val.norm continuous_const
  have hn : U.Nonempty := ⟨0,by change ‖(0 : Fin k → Torus)‖ < ε/2; rw [norm_zero]; positivity⟩
  obtain ⟨n,hn',hp,x,hx,hx'⟩ := h k hk a U hU hn
  refine ⟨n,hn',hp,fun i => ?_⟩
  change ‖x.val‖ < ε/2 at hx
  change ‖((byStep (generator a)) n x).val‖ < ε/2 at hx'
  rw [proj_step] at hx'
  have hq := norm_sub_le (n • a + x.val) x.val
  rw [add_sub_cancel_right] at hq
  exact (norm_le_pi_norm (n • a) i).trans_lt (hq.trans_lt (by linarith))

theorem to_test (h : Bohr R) : Test R := by
  intro k hk a U hu hn
  obtain ⟨x,hx⟩ := hn
  obtain ⟨ε,hε,hs⟩ := Metric.isOpen_iff.mp hu x hx
  obtain ⟨n,hn,hp,hits⟩ := h k hk ε hε a
  refine ⟨n,hn,hp,x,hx,hs ?_⟩
  rw [Metric.mem_ball,Subtype.dist_eq,proj_step,dist_eq_norm,add_sub_cancel_right]
  exact (pi_norm_lt_iff hε).mpr hits

theorem bohr_iff : Bohr R ↔ Test R := ⟨to_test,from_test⟩

end Katznelson.Rotations
end
