module
public import Revision.Tail

/-! Uniform convergence for each integer time and the limiting cocycle law. -/
@[expose] public section
noncomputable section
namespace Katznelson.Drive
open Finset
open scoped Tower.Chain
open Set TopologicalSpace Filter Topology
variable {G : Type} [Group G] [MetricSpace G] [CompactSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
variable [TwoSided G]
namespace Scheme
variable (C : Scheme G)

theorem cauchy (i : ℤ) (x : C.P.Base) : CauchySeq (fun n => C.Q n i x) := by
  rw [Metric.cauchySeq_iff']
  intro ε he
  obtain ⟨j,hj,hh⟩ := ((C.sufficient i).and (C.small.eventually (gt_mem_nhds he))).exists
  exact ⟨j,fun n hn => (C.tail hj hn x).trans_lt (by linarith [C.pos n])⟩

def limit (i : ℤ) (x : C.P.Base) := (cauchySeq_tendsto_of_complete (C.cauchy i x)).choose

theorem tendsto (i : ℤ) (x : C.P.Base) :
    Tendsto (fun n => C.Q n i x) atTop (𝓝 (C.limit i x)) :=
  (cauchySeq_tendsto_of_complete (C.cauchy i x)).choose_spec

theorem near {i : ℤ} {j : ℕ} (hi : |(i:ℝ)| ≤ C.P.T j) (x : C.P.Base) :
    dist (C.limit i x) (C.Q j i x) ≤ C.e j := by
  apply le_of_tendsto ((C.tendsto i x).dist tendsto_const_nhds)
  filter_upwards [eventually_ge_atTop j] with n hn
  exact (C.tail hi hn x).trans (sub_le_self _ (C.pos n).le)

theorem cont (i : ℤ) : Continuous (C.limit i) := by
  have h : TendstoUniformly (fun j => C.Q j i) (C.limit i) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε he
    filter_upwards [C.sufficient i, C.small.eventually (gt_mem_nhds he)] with j hj hs
    exact fun x => (C.near hj x).trans_lt hs
  exact h.continuous (Eventually.of_forall (fun j => C.Qcont j i)).frequently

theorem zero (x : C.P.Base) : C.limit 0 x = 1 := by
  refine tendsto_nhds_unique (C.tendsto 0 x) ?_
  simp only [C.Qzero]
  exact tendsto_const_nhds

theorem add (i j : ℤ) (x : C.P.Base) :
    C.limit (i+j) x = C.limit i (C.P.shift j x) * C.limit j x := by
  apply tendsto_nhds_unique (C.tendsto _ _)
  simp only [Qsum]
  exact (C.tendsto i _).mul (C.tendsto j x)

abbrev X := C.P.Base × G

def system : System C.X where
  run i p := (C.P.shift i p.1,C.limit i p.1 * p.2)
  zero x := by simp [C.P.shift.zero,zero]
  add i j x := by simp only [C.P.shift.add,C.add,mul_assoc]
  cont i := ((C.P.shift.cont i).comp continuous_fst).prodMk
    (((C.cont i).comp continuous_fst).mul continuous_snd)


end Scheme

end Katznelson.Drive
end
