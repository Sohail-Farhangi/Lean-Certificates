module

public import PMix.LawWithin

/-! # The non-bottom levels determine every absolutely continuous finite law -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Motion PMix.Sampling
open MeasureTheory Filter PMix.Cascade
open scoped Classical
namespace PMix.Reversal.Chain

variable {n : ℕ} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain x D δ σ h ω)


variable {p q a u : ℕ} {I J : Fin (n+2)}



variable {l : ℕ}


open scoped InnerProductSpace Topology
variable {E B : Set ℝ} {s r b : ℕ} {K : Fin (n+2)}

variable {ν τ : Measure ℝ} [IsFiniteMeasure ν] [IsFiniteMeasure τ]


theorem within_mass (hn : ν ≪ μ) (ho : IsOpen E) :
    Tendsto (fun q ↦ ν.real (P.fromWithin E q)) atTop (𝓝 (ν.real E)) := by
  have hh : ∀ᵐ t ∂ν, t ∈ Set.Ioo (0:ℝ) 1 := by
    apply hn.ae_le
    unfold μ
    filter_upwards [ae_restrict_mem measurableSet_Ico,ae_restrict_of_ae (volume.ae_ne 0)]
      with t ht hz using ⟨ht.1.lt_of_ne hz.symm,ht.2⟩
  have he := tendsto_integral_of_dominated_convergence (μ := ν)
    (F := fun q ↦ (P.fromWithin E q).indicator (fun _ ↦ (1:ℝ)))
    (f := E.indicator (fun _ ↦ (1:ℝ))) (fun _ ↦ (1:ℝ))
    (fun q ↦ (measurable_const.indicator (P.within_meas E q)).aestronglyMeasurable)
    (integrable_const _) (fun q ↦ .of_forall fun t ↦ by
      by_cases h : t ∈ P.fromWithin E q <;> simp [h])
    (hh.mono fun t ht ↦ tendsto_const_nhds.congr'
      ((P.within_limit ho ht).mono fun q hq ↦ by simp only [Set.indicator,hq]))
  have hv (S : Set ℝ) (h : MeasurableSet S) :
      (∫ t, S.indicator (fun _ ↦ (1:ℝ)) t ∂ν) = ν.real S := integral_indicator_one h
  simpa only [hv E ho.measurableSet,fun q ↦ hv _ (P.within_meas E q)] using he

theorem ext_levels (hn : ν ≪ μ) (ht : τ ≪ μ)
    (h : ∀ q J r, 0 < r → r < P.clock q J →
      ν ((P.level q).floorSet J r) = τ ((P.level q).floorSet J r)) : ν = τ := by
  apply Measure.OuterRegular.ext_isOpen
  intro U ho
  have he (q) : ν (P.fromWithin U q) = τ (P.fromWithin U q) := by
    have hd : Set.PairwiseDisjoint (↑(P.aboveBase U q)) (P.slotSet q) :=
      fun i hi j hj ↦ P.sel_disjoint U q i (mem_filter.mp hi).1 j (mem_filter.mp hj).1
    have hm (b) (hb : b ∈ P.aboveBase U q) : MeasurableSet (P.slotSet q b) :=
      (P.level q).floor_meas (P.sel_lt (mem_filter.mp hb).1)
    rw [fromWithin,measure_biUnion_finset hd hm,measure_biUnion_finset hd hm]
    exact sum_congr rfl fun b hb ↦ h q b.1 b.2 (mem_filter.mp hb).2 (P.sel_lt (mem_filter.mp hb).1)
  have hr : ν.real U = τ.real U := tendsto_nhds_unique (P.within_mass hn ho)
    ((P.within_mass ht ho).congr (fun q ↦ congrArg ENNReal.toReal (he q).symm))
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hr

end PMix.Reversal.Chain
