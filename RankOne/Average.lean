module

public import RankOne.Periodic

/-!
# Give the finite model a uniform random origin

Averaging Dirac masses over all origins makes the period shift invariant.
Counting any selected family of levels now amounts to multiplying the
base probability by the number of selected levels.
-/

@[expose] public section

noncomputable section

set_option maxHeartbeats 1600000

namespace RankOne

open MeasureTheory Filter Set
open scoped Topology ENNReal

variable {ι : Type} [Fintype ι] [Nonempty ι]

def average (f : ι → X) : ProbabilityMeasure X := by
  refine ⟨(Fintype.card ι:ℝ≥0∞)⁻¹ • Measure.sum (fun i ↦ Measure.dirac (f i)),⟨?_⟩⟩
  rw [Measure.smul_apply,Measure.sum_fintype,Measure.finsetSum_apply]
  simp only [measure_univ,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (by finiteness)

lemma average_ae {f : ι → X} {p : X → Prop} (h : ∀ i, p (f i)) :
    ∀ᵐ x ∂(average f : Measure X), p x := by
  rw [ae_iff]
  change ((Fintype.card ι:ℝ≥0∞)⁻¹ • Measure.sum (fun i ↦ Measure.dirac (f i))) _ = 0
  rw [Measure.smul_apply,Measure.sum_fintype,Measure.finsetSum_apply]
  simp [Measure.dirac_apply,h]

lemma average_pres {f : ι → X} {k : ℤ} (e : ι ≃ ι) (h : ∀ i, shift k (f i) = f (e i)) :
    MeasurePreserving (shift k) (average f : Measure X) (average f : Measure X) := by
  refine ⟨(shift_cont _).measurable,?_⟩
  let ν := Measure.sum fun i ↦ Measure.dirac (f i)
  change Measure.map (shift k) ((Fintype.card ι:ℝ≥0∞)⁻¹ • ν) = _ • ν
  have hm := (shift_cont k).measurable.aemeasurable (μ:=ν)
  rw [Measure.map_smul _ hm,show Measure.map (shift k) ν = ν from ?_]
  unfold ν
  rw [Measure.map_sum hm,Measure.sum_fintype,Measure.sum_fintype]
  simp only [Measure.map_dirac,h]
  exact e.sum_comp (fun i ↦ Measure.dirac (f i))

namespace Recipe

variable (R : Recipe)
def periodic (t : ℕ) : ProbabilityMeasure X := average (R.word t)

lemma periodic_pres (t : ℕ) (k : ℤ) :
    MeasurePreserving (shift k) (R.periodic t : Measure X) (R.periodic t : Measure X) :=
  average_pres (Equiv.addRight (k : ZMod (R.h t))) (fun u ↦ R.shift_word t u k)

lemma periodic_sep {s t : ℕ} (hs : s ≤ t) :
    ∀ᵐ x ∂(R.periodic t : Measure X), x ∈ R.separated s :=
  average_ae (R.separated_word hs)

lemma periodic_copy {s t : ℕ} (hs : s < t) :
    ∀ᵐ x ∂(R.periodic t : Measure X), x ∈ R.copied s :=
  average_ae (R.copied_word hs)

/-- Count any selected family of levels, allowing a null exceptional set. -/
lemma count_marks {μ : Measure X} [IsProbabilityMeasure μ] {s : ℕ}
    (hp : ∀ k, MeasurePreserving (shift k) μ μ)
    (h : ∀ᵐ x ∂μ, x ∈ R.separated s)
    {α : Type} [Fintype α] (a : α → ℕ) (ha : Function.Injective a)
    (hb : ∀ i, a i < R.h s) :
    μ.real (⋃ i, mark s (a i)) = (Fintype.card α:ℝ)*μ.real (mark s 0) := by
  classical
  let D := R.separated s
  let L := fun i ↦ mark s (a i) ∩ D
  have e : (⋃ i, mark s (a i)) =ᵐ[μ] ⋃ i, L i := by
    filter_upwards [h] with x hx
    simp [L,D,hx]
  have hd : Pairwise (Function.onFun Disjoint L) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro x ⟨hi,hx⟩ ⟨hj,_⟩
    exact hij (ha (congrArg Fin.val (hx ⟨a i,hb i⟩ ⟨a j,hb j⟩ hi hj)))
  have ml (i) : MeasurableSet (L i) :=
    (mark_meas _ _).inter (R.separated_clopen s).isOpen.measurableSet
  rw [measureReal_congr e,measureReal_iUnion_fintype hd ml]
  have e' (i) : μ.real (L i) = μ.real (mark s 0) := by
    rw [← (hp (-(a i:ℤ))).measureReal_preimage (mark_meas s 0).nullMeasurableSet]
    apply measureReal_congr
    filter_upwards [h] with x hx
    simp [L,D,hx,mark_shift]
  simp [e']

end Recipe
end RankOne
