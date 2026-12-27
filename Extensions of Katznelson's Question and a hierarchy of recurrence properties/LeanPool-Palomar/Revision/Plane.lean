module
public import Revision.GridLift
public import Revision.CountTests
public import Katznelson.OrbitGroup

/-! Existence of a dense translation on the two-torus via a countable basis. -/
@[expose] public section
noncomputable section
namespace Katznelson.Square
open Finset
open Set TopologicalSpace Filter Topology Function MeasureTheory
open scoped NNReal ENNReal


abbrev Plane := Torus × Torus
def Total (a : Plane) := DenseRange fun n : ℤ => n • a

theorem root {n : ℕ} (h : 0 < n) (x : Torus) :
    ∃ t : Torus, n • t = x ∧ ‖t‖ ≤ (1/2:ℝ)/n := by
  have hn : (0:ℝ) < n := by positivity
  obtain ⟨u,rfl,hu⟩ := lift_small x
  have he : |u/(n:ℝ)| ≤ (1/2:ℝ)/n := by rw [abs_div,abs_of_pos hn]; gcongr
  refine ⟨((u/n:ℝ) : Torus),?_,?_⟩
  · rw [← AddCircle.coe_nsmul,nsmul_eq_mul,mul_div_cancel₀ _ hn.ne']
  rwa [(AddCircle.norm_coe_eq_abs_iff _ one_ne_zero).mpr (he.trans
    (by rw [abs_one]; exact div_le_self (by norm_num) (by exact_mod_cast h)))]

theorem exists_total : ∃ a, Total a := by
  let D (B : countableBasis Plane) := ⋃ n : ℕ, (fun x : Plane => n • x) ⁻¹' B.val
  have ho (B) : IsOpen (D B) :=
    isOpen_iUnion fun n => (isOpen_of_mem_countableBasis B.property).preimage
      (continuous_id.const_smul n)
  have hd (B) : Dense (D B) := by
    intro x
    rw [Metric.mem_closure_iff]
    intro ε he
    obtain ⟨y,hy⟩ := nonempty_of_mem_countableBasis B.property
    obtain ⟨m,hm⟩ := exists_nat_one_div_lt he
    let n := m+1
    have hn : 0 < n := Nat.succ_pos _
    have hs : (1/2:ℝ)/n < ε := by
      apply lt_of_le_of_lt _ hm
      rw [show (n:ℝ) = m+1 from Nat.cast_succ _]
      gcongr
      norm_num
    obtain ⟨u,hu,du⟩ := root hn (y.1 - n • x.1)
    obtain ⟨v,hv,dv⟩ := root hn (y.2 - n • x.2)
    refine ⟨(u,v)+x, Set.mem_iUnion.mpr ⟨n,?_⟩,?_⟩
    · have hf : n • ((u,v)+x) = y := by
        rw [smul_add]
        exact Prod.ext (by change n • u + n • x.1 = _; rw [hu,sub_add_cancel])
          (by change n • v + n • x.2 = _; rw [hv,sub_add_cancel])
      rwa [Set.mem_preimage,hf]
    rw [dist_comm,dist_eq_norm,add_sub_cancel_right,Prod.norm_def]
    exact max_lt (du.trans_lt hs) (dv.trans_lt hs)
  obtain ⟨a,ha⟩ := (dense_iInter_of_isOpen ho hd).nonempty
  refine ⟨a,dense_iff_inter_open.mpr fun V hv ⟨y,hy⟩ => ?_⟩
  obtain ⟨B,hB,hy',hs⟩ := (isBasis_countableBasis Plane).exists_subset_of_mem_open hy hv
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp ha ⟨B,hB⟩)
  exact ⟨n • a,hs hn, (n:ℤ),natCast_zsmul a n⟩

end Katznelson.Square
end
