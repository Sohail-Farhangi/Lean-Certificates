module
public import Revision.AWSheet
public import Revision.AWSigned

/-! Bilinear identities in the auxiliary mean. -/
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

def blend (α : Weight) (f : ℤ → Field Z) : Field Z := fun x => Disk.blend α (fun j => f j x)
def split (a b : Field Z) : Field Z := fun x => Disk.gap (a x) (b x)
def mid (a b : Field Z) : Field Z := fun x => Disk.mid (a x) (b x)

theorem gram_blend (α : Weight) (f : ℤ → Field Z) (g : Field Z) :
    gram M (blend α f) g = α.avg (fun t => gram M (f t) g) := by
  unfold gram blend
  rw [← M.avg α (fun n => gramB (f n) g)]
  apply congrArg M.E; funext x
  simp only [Disk.blend_vec,Weight.avg,sum_inner,real_inner_smul_left,smul_eq_mul]

theorem gram_split (f g h : Field Z) :
    gram M (split f g) h = (gram M f h - gram M g h)/2 := by
  unfold gram split
  simp_rw [Disk.gap_vec,real_inner_smul_left,inner_sub_left]
  have hh : Bnd (fun x => ⟪(f x).vec, (h x).vec⟫ - ⟪(g x).vec, (h x).vec⟫) := by
    simpa [sub_eq_add_neg] using (gramB f h).add ((gramB g h).scale (-1))
  rw [M.scale hh,M.sub (gramB f h) (gramB g h)]
  ring

theorem gram_mid (f g h : Field Z) :
    gram M (mid f g) h = (gram M f h + gram M g h)/2 := by
  unfold gram mid
  simp_rw [Disk.mid_vec,real_inner_smul_left,inner_add_left]
  rw [M.scale ((gramB f h).add (gramB g h)),M.add (gramB f h) (gramB g h)]
  ring
end Walsh

end Katznelson.Lifting.Averaging
end
