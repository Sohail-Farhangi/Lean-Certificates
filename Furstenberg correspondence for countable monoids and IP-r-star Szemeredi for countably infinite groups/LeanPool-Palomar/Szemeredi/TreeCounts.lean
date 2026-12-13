module

public import Szemeredi.TreeVariance
public import Mathlib.Probability.Independence.InfinitePi

/-! # Ball and sphere frequencies versus measure-preserving density in the free group -/
@[expose] public section
noncomputable section
open Set FreeGroup MeasureTheory Filter ProbabilityTheory Topology
namespace Szemeredi.Tree

abbrev F := FreeGroup (Fin 2)

theorem sphere_finite (n : ℕ) : {x : F | x.norm = n}.Finite := by
  refine (Set.finite_range (fun f : Fin n → Fin 2 × Bool => FreeGroup.mk (List.ofFn f))).subset ?_
  intro x hx
  change x.toWord.length = n at hx
  subst n
  exact ⟨x.toWord.get,by simp [List.ofFn_get,mk_toWord]⟩

theorem ball_finite (n : ℕ) : {x : F | x.norm ≤ n}.Finite := by
  refine ((Set.finite_Iic n).biUnion (fun k _ => sphere_finite k)).subset ?_
  exact fun x hx => Set.mem_iUnion₂.mpr ⟨x.norm,hx,rfl⟩

def sphere (n : ℕ) : Finset F := (sphere_finite n).toFinset
def ball (n : ℕ) : Finset F := (ball_finite n).toFinset

@[simp] theorem mem_sphere {n : ℕ} {x : F} : x ∈ sphere n ↔ x.norm = n :=
  (sphere_finite n).mem_toFinset

@[simp] theorem mem_ball {n : ℕ} {x : F} : x ∈ ball n ↔ x.norm ≤ n :=
  (ball_finite n).mem_toFinset

/-- Distinct positive words give a sufficient exponential lower bound. -/
theorem sphere_growth (n : ℕ) : 2^n ≤ (sphere n).card := by
  let L (f : Fin n → Fin 2) := (List.ofFn f).map (fun a => (a,true))
  let w f := FreeGroup.mk (L f)
  have hr (f) : IsReduced (L f) :=
    (List.pairwise_map.mpr (List.pairwise_of_forall fun _ _ _ => rfl)).isChain
  have he (f) : (w f).toWord = L f :=
    FreeGroup.toWord_mk.trans (hr f).reduce_eq
  have hj : Function.Injective w := by
    intro f g h
    have h' := congrArg FreeGroup.toWord h
    rw [he,he] at h'
    apply List.ofFn_injective
    exact (List.map_injective_iff.mpr (show Function.Injective (fun a : Fin 2 => (a,true))
      from fun _ _ ha => congrArg Prod.fst ha)) h'
  have hm : Set.MapsTo w (↑(Finset.univ : Finset (Fin n → Fin 2))) ↑(sphere n) := by
    intro f _
    apply mem_sphere.mpr
    rw [FreeGroup.norm,he]
    simp [L]
  simpa [Fintype.card_fun] using Finset.card_le_card_of_injOn w hm hj.injOn

theorem ball_growth (n : ℕ) : 2^n ≤ (ball n).card :=
  (sphere_growth n).trans (Finset.card_le_card fun _ h => mem_ball.mpr (mem_sphere.mp h).le)

theorem reciprocal_sum (W : ℕ → Finset F) (hw : ∀ n, 2^n ≤ (W n).card) :
    Summable (fun n => 1 / ((W n).card : ℝ)) := by
  apply Summable.of_nonneg_of_le (fun n => by positivity) _
    (summable_geometric_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num))
  intro n
  rw [one_div_pow]
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hw n)

open Classical in
def frequency (B : Set F) (W : Finset F) : ℝ :=
  ((W.filter (· ∈ B)).card : ℝ) / W.card

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {U : F → Ω → ℝ}

omit [MeasurableSpace Ω] in
theorem observed_eq (U : F → Ω → ℝ) (W : Finset F) (ω : Ω) :
    observed (selected U) W ω = frequency (minima (fun x => U x ω)) W := by
  classical
  unfold observed frequency
  simp only [Set.indicator_apply,Pi.one_apply,selected,Set.mem_ofPred_eq,Finset.sum_boole]

theorem frequency_limit {ν : Measure ℝ} [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (hm : ∀ x, Measurable (U x)) (hi : iIndepFun U μ)
    (hl : ∀ x, μ.map (U x) = ν) (W : ℕ → Finset F) (hw : ∀ n, 2^n ≤ (W n).card) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => frequency (minima (fun x => U x ω)) (W n)) atTop (𝓝 (1/5)) := by
  have h := observed_limit (selected U) (selected_meas hm) (selected_mass hm hi hl)
    near near_card (selected_pair hm hi) W (fun n => lt_of_lt_of_le (by positivity) (hw n))
    (reciprocal_sum W hw)
  simpa [observed_eq,Site] using h

abbrev unitLaw : Measure ℝ := volume.restrict (Set.Icc 0 1)

omit [IsProbabilityMeasure μ] in
theorem fair_of_uniform (hm : ∀ x, Measurable (U x)) (hi : iIndepFun U μ)
    (hl : ∀ x, μ.map (U x) = unitLaw) : FairLabels U μ := by
  refine ⟨hm,hi,fun x => ?_⟩
  have he : Iio (1/2 : ℝ) ∩ Icc 0 1 = Ico 0 (1/2) := by
    ext y
    simp only [mem_inter_iff,mem_Iio,mem_Icc,mem_Ico]
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,by linarith [h.2]⟩⟩
  rw [measureReal_def,← Measure.map_apply (hm x) measurableSet_Iio, hl,
    Measure.restrict_apply measurableSet_Iio,he,Real.volume_Ico]
  norm_num

attribute [local instance] wordCountable

/-- The tree example: dmp, both word-metric limits, and exclusion of all nontrivial
subgroup cosets hold simultaneously almost surely. -/
theorem uniform_tree (hm : ∀ x, Measurable (U x)) (hi : iIndepFun U μ)
    (hl : ∀ x, μ.map (U x) = unitLaw) :
    ∀ᵐ ω ∂μ,
      let B := minima (fun x => U x ω)
      dmp B = 1/2 ∧
        Tendsto (fun n => frequency B (ball n)) atTop (𝓝 (1/5)) ∧
        Tendsto (fun n => frequency B (sphere n)) atTop (𝓝 (1/5)) ∧
        ∀ (w : F) (H : Subgroup F), H ≠ ⊥ → ∃ x ∈ H, w*x ∉ B := by
  have hp : IsProbabilityMeasure unitLaw := by
    constructor
    simp [unitLaw,Real.volume_Icc]
  filter_upwards [(fair_of_uniform hm hi hl).density_no_coset,
    frequency_limit hm hi hl ball ball_growth,frequency_limit hm hi hl sphere sphere_growth]
    with ω hω hb hs
  exact ⟨hω.1,hb,hs,hω.2⟩

/-- An unconditional realization on the canonical product space. -/
theorem tree_example :
    ∃ u : F → ℝ, (∀ x, u x ∈ Set.Icc 0 1) ∧
      dmp (minima u) = 1/2 ∧
      Tendsto (fun n => frequency (minima u) (ball n)) atTop (𝓝 (1/5)) ∧
      Tendsto (fun n => frequency (minima u) (sphere n)) atTop (𝓝 (1/5)) ∧
      (∀ (w : F) (H : Subgroup F), H ≠ ⊥ → ∃ x ∈ H, w*x ∉ minima u) ∧
      (∀ C, C ∈ hull (minima u) ↔ Independent {x | C x = true}) := by
  have hp : IsProbabilityMeasure unitLaw := by
    constructor
    simp [unitLaw,Real.volume_Icc]
  let P := Measure.infinitePi (fun _ : F => unitLaw)
  have hp' : IsProbabilityMeasure P := by unfold P; infer_instance
  let V (x : F) (ω : F → ℝ) := ω x
  have hm (x : F) : Measurable (V x) := measurable_pi_apply x
  have hi : iIndepFun V P :=
    iIndepFun_infinitePi (P := fun _ : F => unitLaw) (X := fun _ => id) (fun _ => measurable_id)
  have hl (x : F) : P.map (V x) = unitLaw :=
    Measure.infinitePi_map_eval (fun _ : F => unitLaw) x
  have hs : ∀ᵐ ω ∂P, ∀ x, V x ω ∈ Icc 0 1 := by
    apply ae_all_iff.mpr
    intro x
    rw [ae_iff]
    change P (V x ⁻¹' (Icc 0 1)ᶜ) = 0
    rw [← Measure.map_apply (hm x) measurableSet_Icc.compl,hl,
      Measure.restrict_apply measurableSet_Icc.compl,compl_inter_self,measure_empty]
  obtain ⟨ω,⟨hd,hb,hsp,hc⟩,hu,hw⟩ :=
    ((uniform_tree hm hi hl).and (hs.and (fair_of_uniform hm hi hl).density)).exists
  exact ⟨ω,hu,hd,hb,hsp,hc,hw.2⟩

end Szemeredi.Tree
