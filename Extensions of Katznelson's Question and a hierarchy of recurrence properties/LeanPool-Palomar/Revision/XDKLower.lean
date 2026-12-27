module
public import Revision.XDKPrefix

/-! A quantitative recurrence bound at bounded multiples of every step. -/
@[expose] public section
noncomputable section
namespace Katznelson.Steps.Bands
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace ComplexConjugate
open Lifting.Averaging Lifting.Averaging.Walsh Lifting.Averaging.Weight

open Lifting Szemeredi
variable (Z : Process)
theorem multiples (s : ℕ) {A : Set Z.Y} (hA : Z.Pos A) :
    ∃ (L : ℕ) (δ : ℝ), 0 < δ ∧ ∀ n : ℤ, ∃ j : ℕ,
      0 < j ∧ j ≤ L ∧ δ ≤ Z.μ.real (hits Z s (fun _ => A) (j*n)) := by
  have hd : 0 < Z.μ.real A := ENNReal.toReal_pos hA.2.ne' (measure_ne_top _ _)
  obtain ⟨L,_,δ,hδ,hu⟩ := uniformIP.{0,0} (Graph.Suffix.extend_rows s).recurrence _ hd
  refine ⟨L,δ,hδ,fun n => ?_⟩
  let a := Multiplicative.ofAdd n
  obtain ⟨g,⟨l,hl,hn,rfl⟩,h⟩ :=
    hu _ _ (groupShift Z s) A hA.1 le_rfl (List.replicate L a) (List.length_replicate ..)
  obtain ⟨j,hj,rfl⟩ := List.sublist_replicate_iff.mp hl
  have he : (a^j).toAdd = j*n := by
    change ((j • n : ℤ)) = (j:ℤ)*n
    exact nsmul_eq_mul _ _
  change δ < (groupShift Z s).corr A _ at h
  rw [List.prod_replicate,group_corr,he] at h
  exact ⟨j,Nat.pos_of_ne_zero (by rintro rfl; exact hn rfl),hj,h.le⟩

end Katznelson.Steps.Bands
end
