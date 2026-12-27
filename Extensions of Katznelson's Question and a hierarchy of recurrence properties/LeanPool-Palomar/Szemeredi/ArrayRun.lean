module
public import Szemeredi.ArrayRule

/-! # Sequential execution with fresh uniforms -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace ProbabilityTheory

namespace Szemeredi.Seeds.Diagram

variable {n : ℕ} {Ω W X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {K : Parents n}

def run (f : Rule K X Y) (y₀ : Y) : ℕ → (Fin n → X) → (Fin n → unitInterval) → State n X Y
  | 0, z, _ => (fun _ => y₀,z)
  | j+1, z, u =>
    if hj : j < n then step f ⟨j,hj⟩ (run f y₀ j z u,u ⟨j,hj⟩)
    else run f y₀ j z u

omit [MeasurableSpace X] [MeasurableSpace Y] in
theorem run_succ (f : Rule K X Y) (y₀ : Y) (i : Fin n) (z : Fin n → X)
    (u : Fin n → unitInterval) : run f y₀ (i.val+1) z u =
    step f i (run f y₀ i.val z u,u i) := by
  rw [run, dite_eq_left i.isLt]

theorem run_start (y₀ : Y) : Measurable (fun z : Fin n → X =>
    ((fun _ : Fin n => y₀),z)) := measurable_const.prodMk measurable_id

variable {f : Rule K X Y} {z : W → Fin n → X} {u : W → Fin n → unitInterval}

theorem run_info (hf : ∀ i, Measurable (f i)) (y₀ : Y) (j : ℕ) (hj : j ≤ n) :
    observed (fun w => run f y₀ j (z w) (u w)) ≤ observed z ⊔ prior (fields u) j := by
  induction j with
  | zero =>
    exact (comap_le_comap_of_eq_comp _ (run_start y₀) (f := z) rfl).trans le_sup_left
  | succ j ih =>
    let i : Fin n := ⟨j,hj⟩
    have he := ih (Nat.le_of_succ_le hj)
    have hh := comap_le_comap_of_eq_comp _ (measurable_step hf i)
      (f := fun w => (run f y₀ j (z w) (u w),u w i)) rfl
    change observed (fun w => run f y₀ (i.val+1) (z w) (u w)) ≤ observed z ⊔ prior (fields u) (i.val+1)
    simp_rw [run_succ]
    refine hh.trans ?_
    rw [prior_succ, ← sup_assoc]
    exact (observed_pair (fun w => run f y₀ j (z w) (u w)) (fun w => u w i)).le.trans
      (sup_le_sup he le_rfl)

variable [MeasurableSpace Ω] [MeasurableSpace W] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ν : Measure W} [IsProbabilityMeasure ν] {a : Ω → Fin n → X} {b : Ω → Fin n → Y}

/-- An independent fresh uniform is available at each step.
This formulation also permits unused extra information on the source. -/
structure Fresh (ν : Measure W) (z : W → Fin n → X) (u : W → Fin n → unitInterval) : Prop where
  uniform : ∀ i, MeasurePreserving (fun w => u w i) ν volume
  indep : ∀ i, Indep (observed z ⊔ prior (fields u) i.val) (fields u i) ν

omit [IsProbabilityMeasure μ] in
theorem run_preserving (ha : Measurable a) (hf : ∀ i, Measurable (f i)) (y₀ : Y)
    (hstep : ∀ i, MeasurePreserving (step f i) ((μ.map (stage a b y₀ i.val)).prod volume)
      (μ.map (stage a b y₀ (i.val+1))))
    (hz : MeasurePreserving z ν (μ.map a)) (hu : Fresh ν z u)
    (j : ℕ) (hj : j ≤ n) :
    MeasurePreserving (fun w => run f y₀ j (z w) (u w)) ν (μ.map (stage a b y₀ j)) := by
  induction j with
  | zero =>
    let g := fun r : Fin n → X => ((fun _ : Fin n => y₀), r)
    have hm : Measurable g := run_start _
    have ht : MeasurePreserving g (μ.map a) (μ.map (stage a b y₀ 0)) := by
      refine ⟨hm,?_⟩
      rw [Measure.map_map hm ha]
      apply congrArg (fun G => μ.map G)
      funext w
      simp [g, stage]
    exact ht.comp hz
  | succ j ih =>
    let i : Fin n := ⟨j,hj⟩
    let V := fun w => run f y₀ j (z w) (u w)
    have hV : MeasurePreserving V ν (μ.map (stage a b y₀ j)) := ih (Nat.le_of_succ_le hj)
    have hI : IndepFun V (fun w => u w i) ν :=
      indep_of_indep_of_le_left (hu.indep i) (run_info hf y₀ j (Nat.le_of_succ_le hj))
    have hU := hu.uniform i
    have hP : MeasurePreserving (fun w => (V w,u w i)) ν ((μ.map (stage a b y₀ j)).prod volume) :=
      ⟨hV.measurable.prodMk hU.measurable, by
        rw [hI.map_prod_eq_prod_map_map hV.measurable.aemeasurable hU.measurable.aemeasurable,
          hV.map_eq,hU.map_eq]⟩
    change MeasurePreserving (fun w => run f y₀ (i.val+1) (z w) (u w)) ν _
    simp_rw [run_succ]
    exact (hstep i).comp hP

theorem Ordered.sample [StandardBorelSpace Y] [Nonempty Y]
    (h : Ordered μ K a b) (y₀ : Y) :
    ∃ f : Rule K X Y, (∀ i, Measurable (f i)) ∧
      ∀ (ν : Measure W) [IsProbabilityMeasure ν] (z : W → Fin n → X) (u : W → Fin n → unitInterval),
      MeasurePreserving z ν (μ.map a) → Fresh ν z u →
      MeasurePreserving (fun w => run f y₀ n (z w) (u w)) ν (μ.map (fun w => (b w,a w))) := by
  obtain ⟨f,hf,hs⟩ := h.rules y₀
  refine ⟨f,hf,?_⟩
  intro ν hν z u hz hu
  simpa only [stage_final] using run_preserving h.ma hf y₀ hs hz hu n le_rfl

end Szemeredi.Seeds.Diagram
