module
public import Szemeredi.WAPContents

/-! # Commutation of means and uniform approximation in the WAP algebra -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter TopologicalSpace
open scoped Topology BoundedContinuousFunction
namespace Szemeredi.Amenable

variable {S : Type*} [Monoid S] [TopologicalSpace S] [DiscreteTopology S]

def leftAverage (m : Mean S) (f : S →ᵇ ℝ) : S →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfDiscrete (fun t => m.M (rightTr t f)) (‖f‖+‖f‖) fun a b => by
    have h (u : S) : |m.M (rightTr u f)| ≤ ‖f‖ :=
      (m.bound _).trans (reindex_norm (fun t => t*u) f)
    rw [Real.dist_eq]
    exact (abs_sub _ _).trans (add_le_add (h a) (h b))

variable [Countable S] {f : S →ᵇ ℝ}

/-- Commutation of arbitrary bounded means on the multiplication matrix
of a WAP function. The double integral is on the compact orbit charts. -/
theorem commute_means (hf : WAP f) (m q : Mean S) :
    m.M (smooth q f) = q.M (leftAverage m f) := by
  let X := chart (Function.swap (mat f))
  let Y := chart (mat f)
  have : CompactSpace X := chart_compact (rowBound f)
  have : CompactSpace Y := chart_compact (matBound f)
  let i := chartPoint (Function.swap (mat f))
  let j := chartPoint (mat f)
  obtain ⟨μ,hμ⟩ := realize m i
  obtain ⟨ν,hν⟩ := realize q j
  let P := pairing f
  have hleft (y : Y) : Continuous (fun x => P x y) := pairing_cont_left hf y
  have hright (x : X) : Continuous (P x) := pairing_cont_right hf x
  have hI : Integrable (Function.uncurry P) ((μ : Measure X).prod (ν : Measure Y)) := by
    have hmeas := measurable_uncurry_of_continuous_of_measurable (u := P)
      hleft (fun x => (hright x).measurable)
    exact Integrable.of_bound hmeas.aestronglyMeasurable ‖f‖
      (Eventually.of_forall fun z => pairing_bound z.1 z.2)
  have hF : Continuous (fun x : X => ∫ y, P x y ∂(ν : Measure Y)) :=
    continuous_of_dominated (F := P) (fun x => (hright x).aestronglyMeasurable)
      (fun x => Eventually.of_forall fun y => pairing_bound x y) (integrable_const ‖f‖)
      (Eventually.of_forall hleft)
  have hG : Continuous (fun y : Y => ∫ x, P x y ∂(μ : Measure X)) :=
    continuous_of_dominated (F := fun y x => P x y) (fun y => (hleft y).aestronglyMeasurable)
      (fun y => Eventually.of_forall fun x => pairing_bound x y) (integrable_const ‖f‖)
      (Eventually.of_forall hright)
  have h₁ : observe i _ hF = smooth q f := by
    ext s
    change (∫ y, P (i s) y ∂(ν : Measure Y)) = q.M (tr s f)
    rw [hν _ (hright _)]
    exact congrArg q.M (BoundedContinuousFunction.ext fun t => pairing_eval hf s t)
  have h₂ : observe j _ hG = leftAverage m f := by
    ext t
    change (∫ x, P x (j t) ∂(μ : Measure X)) = m.M (rightTr t f)
    rw [hμ _ (hleft _)]
    exact congrArg m.M (BoundedContinuousFunction.ext fun s => pairing_eval hf s t)
  rw [← h₁,← h₂,← hμ _ hF,← hν _ hG]
  exact integral_integral_swap hI

omit [Monoid S] [Countable S] [DiscreteTopology S] in
theorem in_hull_of_dual_eval {v : S → S →ᵇ ℝ} {u : S →ᵇ ℝ} (m : Mean S)
    (he : ∀ L : (S →ᵇ ℝ) →L[ℝ] ℝ,
      ∃ w : S →ᵇ ℝ, L u = m.M w ∧ ∀ s, w s = L (v s)) :
    u ∈ closure (convexHull ℝ (range v)) := by
  by_contra hu
  obtain ⟨L,r,hlo,hhi⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull _ _).closure isClosed_closure hu
  obtain ⟨w,hw,hs⟩ := he L
  have h : m.M w ≤ m.M (BoundedContinuousFunction.const S r) :=
    m.mono _ _ fun s => (hs s).le.trans (hlo _ (subset_closure
      (subset_convexHull ℝ _ (mem_range_self s)))).le
  rw [m.const_value,← hw] at h
  exact hhi.not_ge h

/-- Even an arbitrary mean acting on right translates produces a function
in the norm-closed convex hull of those translates. -/
theorem smooth_in_hull (hf : WAP f) (q : Mean S) :
    smooth q f ∈ closure (convexHull ℝ (range fun t => rightTr t f)) := by
  apply in_hull_of_dual_eval q
  intro L
  obtain ⟨a,b,m,n,hL⟩ := dual_means L
  refine ⟨a • leftAverage m f - b • leftAverage n f,?_,fun s => (hL (rightTr s f)).symm⟩
  rw [hL,commute_means hf,commute_means hf,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul]

theorem leftAverage_in_hull (hf : WAP f) (m : Mean S) :
    leftAverage m f ∈ closure (convexHull ℝ (range fun s => tr s f)) := by
  apply in_hull_of_dual_eval m
  intro L
  obtain ⟨a,b,q,r,hL⟩ := dual_means L
  refine ⟨a • smooth q f - b • smooth r f,?_,fun s => (hL (tr s f)).symm⟩
  rw [hL,← commute_means hf,← commute_means hf,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul]

theorem WAP.smooth (hf : WAP f) (q : Mean S) : WAP (Amenable.smooth q f) := by
  apply closure_minimal _ closed_wap (smooth_in_hull hf q)
  refine convexHull_min ?_ (wapAlgebra S).toSubmodule.convex
  rintro _ ⟨t,rfl⟩
  exact hf.right t

namespace WAPMean
variable {m n : WAPMean S}

theorem uniform_approx (hm : m.Right) (w : weakAlgebra S) :
    BoundedContinuousFunction.const S (m.M w) ∈
      closure (convexHull ℝ (range fun s => tr s w.val)) := by
  obtain ⟨p,hp⟩ := m.extension
  have he : BoundedContinuousFunction.const S (m.M w) = leftAverage p w.val := by
    ext t
    exact ((hp (rightOnWeak t w)).trans (hm t w)).symm
  rw [he]
  exact leftAverage_in_hull (WeakWAP.wap w.prop) p

theorem unique (hm : m.Right) (hn : n.Left) (w : weakAlgebra S) : m.M w = n.M w := by
  obtain ⟨p,hp⟩ := m.extension
  obtain ⟨q,hq⟩ := n.extension
  have h₁ : leftAverage p w.val = BoundedContinuousFunction.const S (m.M w) := by
    ext t
    exact (hp (rightOnWeak t w)).trans (hm t w)
  have h₂ : smooth q w.val = BoundedContinuousFunction.const S (n.M w) := by
    ext t
    exact (hq (leftOnWeak t w)).trans (hn t w)
  have h := commute_means (WeakWAP.wap w.prop) p q
  rwa [h₁,h₂,p.const_value,q.const_value,eq_comm] at h

end WAPMean
end Szemeredi.Amenable
