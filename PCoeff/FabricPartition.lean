module

public import PCoeff.FabricChart
public import PCoeff.FabricJoint

/-! # The planar area as a disjoint sum over labels -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Fabric
open PMix.Rauzy PMix.Sectors PMix.Zip Suspend
variable {k : ℕ} {p : Rows (Fin k)} {i j : Fin k} {x z : Fin k → ℝ}
  {d g t u y : ℝ} {A : List (Fin k)}

namespace Sheet
variable (B : Sheet k)


def patch (i : Fin k) (E : Set B.Points) :=
  (Ico 0 (B.w i) ×ˢ Ico 0 (B.r i)) ∩
    {q : ℝ × ℝ | B.put (B.L i+q.1) q.2 ∈ E}

def part (i : Fin k) (E : Set B.Points) :=
  (fun q : ℝ × ℝ ↦ q+(-B.L i,0)) ⁻¹' B.patch i E

theorem part_iff {q : ℝ × ℝ} {E : Set B.Points} :
    q ∈ B.part i E ↔ q.1-B.L i ∈ Ico 0 (B.w i) ∧ q.2 ∈ Ico 0 (B.r i) ∧
      B.put q.1 q.2 ∈ E := by
  simp only [part,patch,mem_inter_iff,Set.mem_preimage,mem_prod,Prod.fst_add,Prod.snd_add,
    add_zero,mem_ofPred_eq,← sub_eq_add_neg,add_sub_cancel,and_assoc]

theorem partition (E : Set B.Points) : B.read '' E = ⋃ i, B.part i E := by
  ext q
  rw [mem_iUnion]
  constructor
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨i,u,hu,y,hy,rfl⟩ := B.full p
    refine ⟨i,B.part_iff.mpr ?_⟩
    rw [B.on_tile hu hy]
    simpa only [add_sub_cancel_left] using And.intro hu (And.intro hy hp)
  rintro ⟨i,hi⟩
  obtain ⟨hu,hy,hp⟩ := B.part_iff.mp hi
  exact ⟨_,hp,by simpa using B.on_tile hu hy⟩

theorem apart (E : Set B.Points) (h : i ≠ j) : Disjoint (B.part i E) (B.part j E) := by
  refine disjoint_left.mpr fun q hi hj ↦ h (B.separate (B.part_iff.mp hi).1 (B.part_iff.mp hj).1 ?_)
  simp

end Sheet

end Fabric

end PMix.Fixed
