module
public import Revision.AWInputs

/-! Equation (21.3) on every probability-preserving integer system, without assuming ergodicity or distality. -/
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
variable {Z : Process} {M : Mean Key}

theorem rescale {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f : ℤ → H} {L : H} (ho : Ordinary f L) (c : ℝ) :
    Ordinary (fun n => c • f n) (c • L) := by
  intro ε he
  have h : 0 < ‖c‖ + 1 := by positivity
  let δ := ε / (‖c‖+1)
  have hd : 0 < δ := div_pos he h
  filter_upwards [ho δ hd] with m hm b
  have heq (α : Weight) : α.avg (fun k => c • f (b+k)) = c • α.avg (fun k => f (b+k)) := by
    simp only [Weight.avg,Finset.smul_sum,smul_comm _ c]
  rw [heq,dist_eq_norm,← smul_sub,norm_smul,← dist_eq_norm]
  exact (mul_le_mul (le_add_of_nonneg_right zero_le_one) (hm b) dist_nonneg h.le).trans_eq
    (mul_div_cancel₀ _ h.ne')

theorem interval_convergence (w : Word Z) : ∃ L, Ordinary w.x L := by
  obtain ⟨l,d,r,h,he⟩ := scaled w
  let x : Key := fun _ => 0
  obtain ⟨L,hL⟩ := disk_converges l d h x
  have hh : w.x = fun n => r • (evaluate l n x).vec := funext fun n => he n x
  rw [hh]
  exact ⟨_,rescale hL r⟩

theorem uniform (P : Process → Prop) : Uniform P :=
  fun _ _ => interval_convergence

end Walsh

end Katznelson.Lifting.Averaging
end
