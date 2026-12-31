module

public import PCoeff.ThreadCompact
public import PCoeff.ThreadParam
public import PCoeff.IncidenceFrost

/-! # Geometric probabilities on the exact set of realizable ray parameters -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Thread
open PMix.Tree PMix.Window Radial Radial.Plant LocalTest PMix.Rauzy PMix.Marker
open Return Suspend Tape Pressure Deck
variable {k : ℕ} {r : Rows (Fin k)} {A J : List (Arrow (Fin k))}
  (C : Cut r A J) (hs : Standard r) (hc : Clean (A++J)) {a : ℝ} (M : Margin r A J a)
  {Y : ℤ → Bundle (Gaps r A J)} {ι η : Type} {i : ℤ} {b : Bool}

variable [Fintype ι] [Fintype η] {K ρ T ε : ℝ} {n N l : ℕ}
  (D : Pack (gauge C M) K ρ n ι η) {U : (ι ⊕ η) → Wedge.Square l}
  (S : Spec U)

def patchSet (T : ℝ) (N : ℕ) (b : Bool) :=
  param C hs D.item b '' {ω | LocalTest.Clear (Pass S ρ T) b N ω}

variable [TopologicalSpace (ι ⊕ η)] [DiscreteTopology (ι ⊕ η)]
  [MeasurableSpace (ι ⊕ η)] [BorelSpace (ι ⊕ η)]

theorem rich (hK : 0 < K)
    (ht : Pack.tax K ≤ ε * Pack.speed ρ n (face C hs hc M b))
    {μ : Measure (ℕ → ι ⊕ η)} [IsProbabilityMeasure μ] (hb : Budget D.law μ)
    (hf : ∀ᵐ ω ∂μ, LocalTest.Clear (Pass S ρ T) b N ω) :
    Incidence.Rich (k-1) ε (patchSet C hs M D S T N b) := by
  let y := param C hs D.item b
  have hy : Continuous y := continuous_param C hs D.item b
  have hu : IsCompact (patchSet C hs M D S T N b) := (compact _ _ _).image hy
  refine ⟨hu,μ.map y,⟨by
    rw [Measure.map_apply hy.measurable MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩,?_,?_⟩
  · apply (ae_map_iff hy.measurable.aemeasurable hu.measurableSet).mpr
    filter_upwards [hf] with ω hω
    exact ⟨ω,hω,rfl⟩
  · have hv := (face C hs hc M b).cost_nn
    refine ⟨_,mul_nonneg (Real.exp_pos (Pack.tax K*(N+1))).le hv,?_⟩
    intro x r hr ht'
    rw [measureReal_def,Measure.map_apply hy.measurable Metric.isClosed_closedBall.measurableSet]
    simpa only [Set.preimage,Set.mem_ofPred_eq,Metric.closedBall,dist_eq_norm,measureReal_def] using
      D.balls (face C hs hc M b) hK ht hb hf y
        (fun ω m ↦ point_read C hs hc M D (along_extend D.item b ω) m) (x := x) hr ht'

end Thread

end PMix.Fixed
