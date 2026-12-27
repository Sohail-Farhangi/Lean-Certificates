module
public import Revision.AYCycles

/-! Paragraph on time functions: the ideal and strict interior floor rules. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Times
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

theorem floor_linear (α : ℝ) : GP (fun n => ⌊α * (n : ℝ)⌋) := by
  simpa only [Witness.lin, Fin.sum_univ_one, id_eq] using
    GP.floor (fun _ : Fin 1 => α) (fun _ => id) (fun _ => GP.var)

theorem product (α : ℝ) : Admissible (fun n => n * ⌊α * (n : ℝ)⌋) :=
  Admissible.var.ideal (floor_linear α)

theorem outer (α β : ℝ) :
    Admissible (fun n => ⌊1/3 + β * ((n * ⌊α * (n : ℝ)⌋ : ℤ) : ℝ)⌋) := by
  simpa only [Witness.lin, Fin.sum_univ_one] using
    Admissible.floor (1/3) (by norm_num) (by norm_num) (fun _ : Fin 1 => β)
      _ (fun _ => product α)


end Katznelson.Lifting.Times
end
