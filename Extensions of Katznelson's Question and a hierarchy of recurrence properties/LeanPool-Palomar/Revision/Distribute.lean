module
public import Katznelson.Spacer

/-! Joint grid–Haar couplings for arbitrary compact metrizable groups (Lemma 12.1). Adapted from Katznelson.Spacer. -/
@[expose] public section
noncomputable section
namespace Katznelson.CompactGrid
open Finset
open MeasureTheory
open scoped ENNReal
variable {G : Type} [Group G] [MetricSpace G] [CompactSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]

def whole : TopologicalSpace.PositiveCompacts G :=
  ⟨⟨Set.univ,isCompact_univ⟩,by simp⟩

def law : Measure G := Measure.haarMeasure whole

instance : IsProbabilityMeasure (law (G:=G)) := ⟨Measure.haarMeasure_self (K₀ := whole (G:=G))⟩
instance : (law (G:=G)).IsMulLeftInvariant := by unfold law; infer_instance

variable {m : ℕ}

def Coupled (μ : Measure G) (f : Fin m → G) (δ α : ℝ) : Prop :=
  ∃ K : Fin m → Measure G, (∀ l, IsFiniteMeasure (K l)) ∧
    (∀ l, (K l).real Set.univ = 1/(m:ℝ)) ∧
    (∑ l, K l) = μ ∧ (∑ l, (K l).real {y | δ ≤ dist (f l) y}) < α

def Good (r : Torus → G) (m : ℕ) (δ α : ℝ) :=
  Continuous r ∧ (∀ t u : Torus, ‖u‖ ≤ 1/(m:ℝ) → dist (r (t+u)) (r t) < δ) ∧
  ∀ t : Torus, Coupled (law (G:=G)) (fun l : Fin m => r (t + l.val • root m)) δ α

structure Cells (δ : ℝ) (k : ℕ) where
  point : Fin k → G
  part : Fin k → Set G
  meas : ∀ i, MeasurableSet (part i)
  disj : Pairwise (Function.onFun Disjoint part)
  cover : ⋃ i, part i = Set.univ
  close : ∀ i, ∀ x ∈ part i, dist (point i) x < δ

variable {δ : ℝ} {k : ℕ}

omit [Group G] [IsTopologicalGroup G] in
theorem cells (hδ : 0 < δ) : ∃ k, Nonempty (Cells (G:=G) δ k) := by
  classical
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover (fun y : G => Metric.ball y δ)
    (fun _ => Metric.isOpen_ball)
    (fun x _ => Set.mem_iUnion.mpr ⟨x,Metric.mem_ball_self hδ⟩)
  let e := Fintype.equivFin t
  let u (i : Fin (Fintype.card t)) := (e.symm i).val
  let B (i : Fin (Fintype.card t)) := Metric.ball (u i) δ
  refine ⟨_,⟨u,disjointed B,?_,disjoint_disjointed B,?_,?_⟩⟩
  · intro i
    rw [disjointed_apply]
    exact Metric.isOpen_ball.measurableSet.diff (by
      rw [Finset.sup_eq_iSup]
      exact MeasurableSet.iUnion (fun _ => MeasurableSet.iUnion
        (fun _ => Metric.isOpen_ball.measurableSet)))
  · rw [iUnion_disjointed]
    refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨y,hy,he⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
    exact Set.mem_iUnion.mpr ⟨e ⟨y,hy⟩,by simpa [B,u] using he⟩
  intro i x hx
  rw [dist_comm]
  exact disjointed_le B i hx

omit [Group G] [MetricSpace G] [CompactSpace G] [IsTopologicalGroup G] [BorelSpace G] in
theorem massSum {ι : Type} [Fintype ι] (a : ι → Measure G)
    [∀ i, IsFiniteMeasure (a i)] (E : Set G) :
    (∑ i, a i).real E = ∑ i, (a i).real E := by
  rw [measureReal_def,Measure.finsetSum_apply,ENNReal.toReal_sum (by intros; finiteness)]
  rfl

namespace Cells
variable (C : Cells (G:=G) δ k)
def partLaw (i : Fin k) := law.restrict (C.part i)
instance (i : Fin k) : IsFiniteMeasure (C.partLaw i) := by unfold partLaw; infer_instance

theorem total (E : Set G) : ∑ i, (C.partLaw i).real E = (law (G:=G)).real E := by
  rw [← massSum,← Measure.sum_fintype]
  unfold partLaw
  rw [← Measure.restrict_iUnion C.disj C.meas,C.cover,Measure.restrict_univ]

end Cells

namespace Cells
variable {δ α γ : ℝ} {k m : ℕ} (C : Cells (G:=G) δ k)

def weight (i : Fin k) := (C.partLaw i).real Set.univ

theorem weights : ∑ i, C.weight i = 1 := (C.total Set.univ).trans probReal_univ

structure Slots (γ : ℝ) (f : Fin m → G) where
  pos : 0 < m
  kept : 0 < γ
  block : Fin k → Finset (Fin m)
  poss : ∀ i, 0 < (block i).card
  sep : Pairwise (Function.onFun Disjoint block)
  large : ∀ i, (m:ℝ)*γ*C.weight i ≤ (block i).card
  join : ∀ i, ∀ l ∈ block i, f l = C.point i

namespace Slots
variable {C} {f : Fin m → G} (S : C.Slots γ f)

def coeff (l : Fin m) (i : Fin k) : ℝ :=
  if l ∈ S.block i then γ / (S.block i).card else 0

theorem coeff_nonneg (l : Fin m) (i : Fin k) : 0 ≤ S.coeff l i := by
  have := S.kept
  unfold coeff
  split <;> positivity

theorem summed (i : Fin k) : ∑ l, S.coeff l i = γ := by
  have := S.poss i
  simp only [coeff,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  exact mul_div_cancel₀ _ (by positivity)

theorem capacity (l : Fin m) : ∑ i, S.coeff l i * C.weight i ≤ 1/(m:ℝ) := by
  have hm : (0:ℝ) < m := by exact_mod_cast S.pos
  by_cases h : ∃ i, l ∈ S.block i
  case neg =>
    push Not at h
    simp only [coeff,ite_eq_right (h _),zero_mul,sum_const_zero]
    positivity
  obtain ⟨i,hi⟩ := h
  rw [sum_eq_single i]
  · have hi' := S.poss i
    rw [coeff,ite_eq_left hi,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) hm,
      one_mul,mul_comm _ (m:ℝ),← mul_assoc]
    exact S.large i
  · intro j _ hji
    have hn : l ∉ S.block j := fun hj => disjoint_left.mp (S.sep hji) hj hi
    simp [coeff,hn]
  simp

end Slots

end Cells

namespace Cells.Slots
variable {δ α γ : ℝ} {k m : ℕ} {C : Cells (G:=G) δ k} {f : Fin m → G} (S : C.Slots γ f)

def extra (l : Fin m) : ℝ := 1/(m:ℝ) - ∑ i, S.coeff l i * C.weight i

theorem extra_nonneg (l : Fin m) : 0 ≤ S.extra l := sub_nonneg.mpr (S.capacity l)

theorem extra_sum : ∑ l, S.extra l = 1-γ := by
  have hm := S.pos
  simp only [extra,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [mul_one_div,div_self (by positivity),sum_comm]
  simp_rw [← sum_mul,S.summed]
  rw [← mul_sum,C.weights,mul_one]

def slice (l : Fin m) : Measure G :=
  (∑ i, Real.toNNReal (S.coeff l i) • C.partLaw i) + Real.toNNReal (S.extra l) • law

instance finite (l : Fin m) : IsFiniteMeasure (S.slice l) := by
  unfold slice
  infer_instance

theorem mass (l : Fin m) (E : Set G) :
    (S.slice l).real E = (∑ i, S.coeff l i * (C.partLaw i).real E) +
      S.extra l * (law (G:=G)).real E := by
  rw [slice,measureReal_add_apply,massSum]
  simp only [measureReal_def,Measure.smul_apply,ENNReal.smul_def,smul_eq_mul,ENNReal.toReal_mul,
    ENNReal.coe_toReal,Real.coe_toNNReal _ (S.extra_nonneg l),
    Real.coe_toNNReal _ (S.coeff_nonneg l _)]

theorem marginal : ∑ l, S.slice l = law := by
  apply Measure.ext
  intro E _
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  change (∑ l, S.slice l).real E = (law (G:=G)).real E
  rw [massSum]
  simp_rw [S.mass]
  rw [sum_add_distrib,← sum_mul,S.extra_sum,sum_comm]
  simp_rw [← sum_mul,S.summed]
  rw [← mul_sum,C.total]
  ring

theorem bad (l : Fin m) :
    (S.slice l).real {y | δ ≤ dist (f l) y} ≤ S.extra l := by
  let E := {y | δ ≤ dist (f l) y}
  have hm : MeasurableSet E :=
    (isClosed_le continuous_const (continuous_const.dist continuous_id)).measurableSet
  rw [S.mass,sum_eq_zero,zero_add]
  · exact mul_le_of_le_one_right (S.extra_nonneg l) measureReal_le_one
  intro i _
  by_cases hl : l ∈ S.block i
  case neg => simp [coeff,hl]
  have he : E ∩ C.part i = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro y ⟨hy,hi⟩
    exact (C.close i y hi).not_ge (by rw [← S.join i l hl]; exact hy)
  unfold partLaw
  rw [measureReal_restrict_apply hm,he,measureReal_empty,mul_zero]

include S in
theorem coupled (hγ : 1-γ < α) : Coupled (law (G:=G)) f δ α := by
  refine ⟨S.slice,S.finite,fun l => ?_,S.marginal,?_⟩
  · rw [S.mass,probReal_univ,mul_one,extra]
    unfold weight
    ring
  exact lt_of_le_of_lt (sum_le_sum (fun l _ => S.bad l)) (by rw [S.extra_sum]; exact hγ)

end Cells.Slots

end Katznelson.CompactGrid
end
