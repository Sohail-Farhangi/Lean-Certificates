module
public import Revision.Hausdorff
public import Mathlib.Topology.Baire.LocallyCompactRegular
public import Katznelson.QuotientDescent
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! Factor translates of a continuous test through a compact metric space. -/
@[expose] public section
noncomputable section
namespace Katznelson.Hull
open Finset
open Set TopologicalSpace Filter Topology Function


variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
  [SeparatelyContinuousMul G]

def scans (a : G) (f : C(G,ℝ)) (x : G) (n : ℤ) := f (a^n*x)

omit [CompactSpace G] [T2Space G] in
theorem scans_cont (a : G) (f : C(G,ℝ)) : Continuous (scans a f) :=
  continuous_pi fun _ => f.continuous.comp (continuous_const_mul _)

omit [T2Space G] in
theorem descent {a : G} (hd : DenseRange (fun n : ℤ => a^n)) (f : C(G,ℝ)) (x : G) :
    ∃ h : C(Set.range (scans a f),ℝ), ∀ y, h ⟨scans a f y,Set.mem_range_self _⟩ = f (x*y) := by
  let p := Set.rangeFactorization (scans a f)
  have hp : Continuous p := (scans_cont a f).subtype_mk _
  have hs (y z) (he : p y = p z) : f (x*y) = f (x*z) := by
    refine hd.induction_on x (isClosed_eq (f.continuous.comp (continuous_mul_const y))
      (f.continuous.comp (continuous_mul_const z))) (fun n => ?_)
    exact congrFun (congrArg Subtype.val he) n
  obtain ⟨h,hc,hh⟩ := compact_descent hp Set.rangeFactorization_surjective
    (f.continuous.comp (continuous_const_mul x)) hs
  exact ⟨⟨h,hc⟩,hh⟩

theorem uniform_patch {a : G} (hd : DenseRange (fun n : ℤ => a^n)) (f : C(G,ℝ))
    {ε : ℝ} (he : 0 < ε) :
    ∃ V : Set G, IsOpen V ∧ V.Nonempty ∧
      ∀ x ∈ V, ∀ y ∈ V, ∀ z : G, |f (x*z) - f (y*z)| ≤ ε := by
  let D := Set.range (scans a f)
  have : CompactSpace D := isCompact_iff_compactSpace.mp (isCompact_range (scans_cont a f))
  let p := Set.rangeFactorization (scans a f)
  let F := denseSeq C(D,ℝ)
  let K (i : ℕ) := ⋂ z : G, {x | |f (x*z) - F i (p z)| ≤ ε/2}
  have hc (i) : IsClosed (K i) := isClosed_iInter fun z =>
    isClosed_le ((f.continuous.comp (continuous_mul_const z)).sub continuous_const).abs
      continuous_const
  have hU : (⋃ i, K i) = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨h,hh⟩ := descent hd f x
    obtain ⟨i,hi⟩ := (denseRange_denseSeq C(D,ℝ)).exists_dist_lt h (half_pos he)
    refine mem_iUnion.mpr ⟨i,mem_iInter.mpr fun z => ?_⟩
    change |f (x*z) - F i (p z)| ≤ ε/2
    rw [← hh,← Real.dist_eq]
    exact (ContinuousMap.dist_apply_le_dist _).trans hi.le
  obtain ⟨i,hi⟩ : ∃ i, (interior (K i)).Nonempty := by
    by_contra! h
    have hm := interior_iUnion_eq_empty_of_isClosed_nat hc (by
      intro i
      rw [IsNowhereDense,(hc i).closure_eq]
      simpa using h i)
    simp [hU] at hm
  refine ⟨_,isOpen_interior,hi,fun x hx y hy z => ?_⟩
  have hu : |f (x*z) - F i (p z)| ≤ ε/2 := mem_iInter.mp (interior_subset hx) z
  have hv : |f (y*z) - F i (p z)| ≤ ε/2 := mem_iInter.mp (interior_subset hy) z
  rw [abs_sub_comm] at hv
  exact (abs_sub_le _ _ _).trans ((add_le_add hu hv).trans_eq (add_halves _))

end Katznelson.Hull
end
