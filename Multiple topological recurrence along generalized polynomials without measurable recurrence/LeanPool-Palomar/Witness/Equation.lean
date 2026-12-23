module
public import Witness.IndicatorCorr
/-! Equation (1.4) from placement frequencies. -/
@[expose] public section
noncomputable section
namespace Witness.Tower.Plan
open Filter MeasureTheory Set
open scoped Topology InnerProductSpace
variable {X : Type*} [MeasurableSpace X] {C : Clock X} {B : Plan C}
  {T : ℕ → Tile} {ε : ℕ → ℝ} {η : ℝ}

theorem Balanced.limit (h : B.Balanced T) (hs : SpaceRoom C T ε η) :
    Equation14 (B.system T).koopmanRep (B.V T) (along T C.P) := by
  refine extend_corr B.obs_exhausts _ _ ?_
  intro A D hA hD a b
  have ha := B.obs_exhausts.meas hA
  have hd := B.obs_exhausts.meas hD
  have ht := (h.events hs ha hD).smul_const (⟪a,b⟫_ℂ)
  have h0 := B.short_coeff T ha hd a b 1
  rw [map_one] at h0
  change ⟪_, B.V T (testFn (B.system T).measure hd b)⟫_ℂ = _ at h0
  unfold Corr average
  rw [map_add,map_smul,map_smul,map_add,inner_add_right,inner_smul_right,
      inner_smul_right,inner_add_right,h0,B.short_coeff T ha hd a b step,
      B.short_coeff T ha hd a b step⁻¹]

  convert ht using 2
  · rename_i g
    exact inner_test ha (hd.preimage ((B.system T).preserves g).measurable) a b _
      (koop_test (B.system T) hd b g)
  · simp only [Complex.real_smul,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_div,
      Complex.ofReal_ofNat]
    ring
end Witness.Tower.Plan
