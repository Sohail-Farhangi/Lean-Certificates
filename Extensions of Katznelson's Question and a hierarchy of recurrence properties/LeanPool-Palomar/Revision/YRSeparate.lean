module
public import Revision.YRLinear

/-! Away from the closed periodic part, all nonconstant polynomial coordinates are orthogonal to the origin. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.RationalPart
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Degree Clock Joining ZeroMean.Realized
variable {Z : Process} {J : Law Z}

theorem separate (h : Moments J) (hs : Stable J) {p : Poly} (hp : p.natDegree ≠ 0)
    {f : Space Z} (hf : f ∈ (per Z)ᗮ) (g : Space Z) : ⟪J.copy p f,J.copy 0 g⟫ = 0 := by
  induction p using (measure (fun p : Poly => p.natDegree)).wf.induction generalizing g with
  | h p ih =>
    by_cases hl : p.natDegree = 1
    · rw [← shift hs (-p) p 0 0,taylor_zero,taylor_zero,neg_add_cancel,add_zero,
        J.cond_eq,real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).mp hf _ (linear h hs (by rw [natDegree_neg,hl]) g)
    have hb : Tendsto (fun i : ℕ => J.plane.CP.A (i:ℤ) (J.copy 0 g)) atTop
        (𝓝 (J.copy 0 g)) := by
      change Tendsto (fun i : ℕ => J.U (b (i:ℤ)) (J.copy 0 g)) _ _
      simp only [J.copy_b]
      exact tendsto_const_nhds
    apply no_pair _ hb
    intro i j hij
    change ⟪J.U (b ((j:ℤ)-i)) (J.copy p f),J.copy p f⟫ = 0
    rw [moving,← shift hs (-p) _ _ 0,taylor_zero,taylor_zero,neg_add_cancel,neg_add_eq_sub]
    apply ih
    · show (taylor _ p - p).natDegree < p.natDegree
      exact (difference (k:=p.natDegree-1) (by omega) _).trans_lt (by omega)
    · intro he
      have hx := shift_unique (p:=p) (by omega) (a:=(j:ℤ)-i) (c:=0) (by rwa [taylor_zero])
      omega


end Katznelson.Lifting.Averaging.RationalPart
end
