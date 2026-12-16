module
public import Katznelson.JointStream
public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
public import Mathlib.Topology.Algebra.Group.SubmonoidClosure

@[expose] public section
noncomputable section
namespace Katznelson.Steps
open Function Set Filter Topology

def Total (α : UnitAddCircle) := ∀ m : ℕ, 0 < m →
  DenseRange fun n : ℕ => n • (m • α)

theorem total_irrational {α : ℝ} (h : Irrational α) : Total (α : UnitAddCircle) := by
  intro m hm
  apply denseRange_zsmul_iff_nsmul.mp
  rw [← AddCircle.coe_nsmul]
  apply AddCircle.denseRange_zsmul_coe_iff.mpr
  rw [nsmul_eq_mul,div_one]
  exact h.natCast_mul hm.ne'

theorem Total.hit {α : UnitAddCircle} (h : Total α) (c : UnitAddCircle) :
    DenseRange fun n : ℕ => c + (n+1) • α := by
  have hd : DenseRange (fun n : ℕ => n • α) := by simpa using h 1 one_pos
  have h' : DenseRange (fun n : ℕ => (c + α) + n • α) :=
    (Homeomorph.addLeft (c+α)).surjective.denseRange.comp hd
      (Homeomorph.addLeft (c+α)).continuous
  simpa only [succ_nsmul,add_assoc,add_comm α] using h'

end Katznelson.Steps
end
