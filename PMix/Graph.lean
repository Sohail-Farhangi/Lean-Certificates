module

public import PMix.Consequences
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # Graph probabilities of iterates

We retain the original real coordinates. All graph measures are carried
by the same compact square, so Prokhorov gives a convergent subsequence
without introducing endpoint identifications or quotient maps.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace PMix

abbrev CouplingSpace := ProbabilityMeasure (ℝ × ℝ)

def unitLaw : ProbabilityMeasure ℝ := ⟨μ, mu_probability⟩

def graph (T : ℝ → ℝ) (n : ℕ) : CouplingSpace :=
  unitLaw.map (fun x ↦ (x, T^[n] x))

def FixedMarginals (ρ : CouplingSpace) : Prop :=
  ρ.map Prod.fst = unitLaw ∧ ρ.map Prod.snd = unitLaw

/-- Limits at times escaping to infinity, not merely points in the closure. -/
def GraphLimit (T : ℝ → ℝ) (ρ : CouplingSpace) : Prop :=
  ∃ p : ℕ → ℕ, Tendsto p atTop atTop ∧
    Tendsto (fun j ↦ graph T (p j)) atTop (𝓝 ρ)

variable {T : ℝ → ℝ} {p : ℕ → ℕ} {ρ : CouplingSpace}

theorem graph_measurable (hT : Measurable T) (n : ℕ) :
    Measurable (fun x ↦ (x, T^[n] x)) := measurable_id.prodMk (hT.iterate n)

theorem graph_apply (hT : Measurable T) (n : ℕ) {E : Set (ℝ × ℝ)} (hE : MeasurableSet E) :
    (graph T n : Measure (ℝ × ℝ)) E = μ {x | (x,T^[n] x) ∈ E} :=
  Measure.map_apply (graph_measurable hT n) hE

theorem graph_rect (hT : Measurable T) (n : ℕ)
    {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (graph T n : Measure (ℝ × ℝ)).real (A ×ˢ B) = corr T A B n :=
  congrArg ENNReal.toReal (graph_apply hT n (hA.prod hB))

theorem graph_marginals (hT : MeasurePreserving T μ μ) (n : ℕ) :
    FixedMarginals (graph T n) := by
  constructor
  · apply ProbabilityMeasure.toMeasure_injective
    change ((μ.map (fun x ↦ (x,T^[n] x))).map Prod.fst) = μ
    rw [Measure.map_map measurable_fst (graph_measurable hT.measurable n)]
    exact Measure.map_id
  · apply ProbabilityMeasure.toMeasure_injective
    change ((μ.map (fun x ↦ (x,T^[n] x))).map Prod.snd) = μ
    rw [Measure.map_map measurable_snd (graph_measurable hT.measurable n)]
    exact (hT.iterate n).map_eq

theorem GraphLimit.marginals (h : GraphLimit T ρ)
    (hT : MeasurePreserving T μ μ) : FixedMarginals ρ := by
  obtain ⟨q,_,hq⟩ := h
  constructor
  · have hf := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hq continuous_fst
    simp only [fun j ↦ (graph_marginals hT (q j)).1] at hf
    exact tendsto_nhds_unique hf tendsto_const_nhds
  · have hf := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hq continuous_snd
    simp only [fun j ↦ (graph_marginals hT (q j)).2] at hf
    exact tendsto_nhds_unique hf tendsto_const_nhds

theorem graph_compact (hT : MeasurePreserving T μ μ) :
    IsCompact (closure (range (graph T))) := by
  apply isCompact_closure_of_isTightMeasureSet
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  refine ⟨Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, isCompact_Icc.prod isCompact_Icc, ?_⟩
  rintro ν ⟨ρ, ⟨n,rfl⟩,rfl⟩
  rw [graph_apply hT.measurable n (measurableSet_Icc.prod measurableSet_Icc).compl]
  apply le_trans _ hε.le
  apply le_of_eq
  rw [measure_eq_zero_iff_ae_notMem]
  have hi : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1 :=
    (ae_restrict_mem measurableSet_Ico).mono fun _ hx ↦ Ico_subset_Icc_self hx
  filter_upwards [hi,(hT.iterate n).quasiMeasurePreserving.ae hi] with x hx hn
  exact fun h ↦ h ⟨hx, hn⟩

theorem graph_extract (hT : MeasurePreserving T μ μ)
    (hp : Tendsto p atTop atTop) :
    ∃ (ρ : CouplingSpace) (ψ : ℕ → ℕ), StrictMono ψ ∧ GraphLimit T ρ ∧
      Tendsto (fun j ↦ graph T (p (ψ j))) atTop (𝓝 ρ) := by
  obtain ⟨ρ,_,ψ,hψ,hρ⟩ := (graph_compact hT).tendsto_subseq
    (x := fun j ↦ graph T (p j)) (fun j ↦ subset_closure (mem_range_self _))
  exact ⟨ρ,ψ,hψ,⟨p ∘ ψ,hp.comp hψ.tendsto_atTop,hρ⟩,hρ⟩

end PMix
