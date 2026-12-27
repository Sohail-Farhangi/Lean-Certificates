module
public import Revision.ACoset

/-! The one-frequency test gives simultaneous return on every compact metrizable group. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace

variable {V : Times} (h : Windows V)
include h

theorem Windows.box (r : ℕ) (B : Box) : ∃ v ∈ V r, v+1 ∈ B.region := by
  let U := ⋂ i, {y : Fin B.d → Torus | ‖y i + B.α i‖ < B.ε}
  have ho : IsOpen U := isOpen_iInter_of_finite fun i => isOpen_lt
    (((continuous_apply i).add continuous_const).norm) continuous_const
  have hx : -B.α ∈ U := Set.mem_iInter.mpr fun i => by
    simpa using B.rad
  obtain ⟨_,hy,v,hv,rfl⟩ := mem_closure_iff.mp (Set.mem_iInter.mp (target h B.α) r) U ho hx
  refine ⟨v,hv,fun i => ?_⟩
  rw [add_smul,one_smul]
  exact Set.mem_iInter.mp hy i

theorem Windows.hits : Hits V := by
  intro K _ _ _ _ g
  have he (i : ℕ) : ∃ n : ℕ, (n:ℤ) ∈ V i ∧ dist (g^(n+1)) 1 < 1/((i:ℝ)+1) := by
    obtain ⟨B,hB⟩ := placed_powers g (Metric.ball_mem_nhds 1
      (show (0:ℝ) < 1/((i:ℝ)+1) by positivity))
    obtain ⟨v,hv,hb⟩ := h.box i B
    refine ⟨v.toNat,by rwa [Int.toNat_of_nonneg (h.pos i v hv)],?_⟩
    rw [← zpow_natCast,Nat.cast_succ,Int.toNat_of_nonneg (h.pos i v hv)]
    exact hB _ hb
  choose n hn hh using he
  refine ⟨n,hn,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  obtain ⟨j,hj⟩ := exists_nat_one_div_lt hε
  filter_upwards [eventually_ge_atTop j] with i hi
  exact (hh i).trans_le ((by gcongr : 1/((i:ℝ)+1) ≤ 1/((j:ℝ)+1)).trans hj.le)

end Katznelson.Lifting.Averaging
end
