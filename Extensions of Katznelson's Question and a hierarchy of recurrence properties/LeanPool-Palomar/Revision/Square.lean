module
public import Revision.SqOnly
public import Revision.SqDistal

/-! Proposition 21.3: the square obstruction is a strictly ergodic distal toral skew product. -/
@[expose] public section
noncomputable section
namespace Katznelson.Square
open Finset
open Set TopologicalSpace Filter Topology Function MeasureTheory
open scoped NNReal ENNReal


open Revised Drive Paper
theorem half_nonzero : halfTurn ≠ 0 := by
  have h : ‖halfTurn‖ = |(1/2:ℝ)| :=
    (AddCircle.norm_coe_eq_abs_iff _ one_ne_zero).mpr (by norm_num)
  intro he
  rw [he] at h
  norm_num at h

/-- The equality is imposed at all positive squares, including n=1. -/
theorem proposition21_3 :
    ∃ (α : Torus) (R : Plane ≃ₜ Plane), Strict R ∧ Distal (action R) ∧
      (∀ n : ℕ, 0 < n → (R : Plane → Plane)^[n^2] (0,0) =
        (n^2 • α, ((1/2:ℝ) : Torus))) ∧
      ∃ V : Set Plane, IsOpen V ∧ (0,0) ∈ V ∧
        ∀ n : ℕ, 0 < n → (R : Plane → Plane)^[n^2] (0,0) ∉ V := by
  obtain ⟨a,ha⟩ := exists_total
  obtain ⟨R⟩ := run ha
  have hs := strict_of_system R.T (R.minimal ha (R.unique ha)) (R.unique ha)
  rw [show R.T.homeo 1 = R.skew from Homeomorph.ext
    (fun x => congrFun (at_one R.skew) x)] at hs
  refine ⟨a.1,R.skew,hs,R.distal,fun _ hn => R.squares hn,
    Prod.snd ⁻¹' ({halfTurn} : Set Torus)ᶜ,isClosed_singleton.isOpen_compl.preimage
    continuous_snd,Ne.symm half_nonzero,fun n hn => ?_⟩
  rw [R.squares hn]
  exact fun h => h rfl

end Katznelson.Square
end
