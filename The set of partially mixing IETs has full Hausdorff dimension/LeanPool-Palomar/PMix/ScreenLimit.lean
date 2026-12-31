module

public import PMix.ScreenSum
public import PMix.ScreenFull

/-! # Removing the mesh by dominated convergence -/
@[expose] public section
noncomputable section
namespace PMix.Reversal.Atlas
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.L.m} {δ : ℝ} {D : Settings U.family.A}

open MeasureTheory PMix.Zip
open PMix.Slicing
open PMix.Components PMix.Variation PMix.Observation ProbabilityTheory
open scoped ProbabilityTheory

variable {X : Type*} [MeasurableSpace X] (A : U.Admitted ω D δ)

namespace Admitted
variable {u : U.states ω} {b : ℕ → ℕ} {p : Plane} {t : ℝ}



open PMix.Twist PMix.Sectors Period
open scoped Classical ComplexConjugate


open PMix.Twist.Hull
variable {J : ProbabilityMeasure Graph} {k : ℕ → ℕ} {f : Graph → ℝ} {F : ℕ → Graph → ℝ}

open PMix.Tower
variable {M : ProbabilityMeasure ℝ} {ρ : ProbabilityMeasure (Book (n+2))}

open PMix.Motion Stage
variable {j : ℕ} {i I K : Fin (n+2)} {r l : ℕ}

variable {L : ProbabilityMeasure Picture}
    {π : A.chain.Channel → ProbabilityMeasure (Book (n+2))}

set_option synthInstance.maxSize 4096

open PMix.Reversal.Strip
variable {M : Fin (n+2)} {s a s' a' : ℕ} {α β : ℝ} {E B B' : Set ℝ}

namespace Screen
variable {g : Plane → ℝ}


include A in
theorem passage (h : Both u (L.map Prod.fst))
    (hm : Measurable g) (hg : ∀ p, |g p| ≤ 1) :
    Tendsto (fun N ↦ ∫ z, cover u N z.1 * g z.2 ∂(L : Measure Picture))
      atTop (𝓝 (∫ z, apartWeight z.1 * g z.2 ∂(L : Measure Picture))) := by
  have hf : MeasurePreserving Prod.fst (L : Measure Picture) (L.map Prod.fst : Measure Graph) :=
    ⟨measurable_fst,rfl⟩
  have hl := (h.fst.comp hf).quasiMeasurePreserving.ae (A.inside_chart u)
  have hr := (h.snd.comp hf).quasiMeasurePreserving.ae (A.inside_chart u)
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1:ℝ))
    (fun N ↦ (((mcover u N).comp measurable_fst).mul
      (hm.comp measurable_snd)).aestronglyMeasurable) (integrable_const _) ?_ ?_
  · intro N
    filter_upwards [hl,hr] with z hz hw
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hg _)).trans
      (cover_bound A (q := z.1) hz.1 hw.1 N)
  filter_upwards [hl,hr] with z hz hw
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [cover_full A (q := z.1) hz.1 hw.1 hz.2.1 hw.2.1] with N hN
  rw [hN]

theorem apart_zero (v : A.SpectralView A.chain.channels u L b k π)
    (he : a' < A.chain.clock s' i) (hr : a+1 < A.chain.clock s M) :
    (∫ z, apartWeight z.1 * gapTest ((U.stage ω s').floorSet i a')
      ((U.stage ω s).floorSet M a) ((U.stage ω s).floorSet M (a+1)) z.2
        ∂(L : Measure Picture)) = 0 := by
  have hm := mgapTest ((U.stage ω s').floor_meas he)
    ((U.stage ω s).floor_meas (Nat.lt_of_succ_lt hr)) ((U.stage ω s).floor_meas hr)
  have h := passage A (A.both v.state (A.picture_limit v.law)) hm (gap_bound _ _ _)
  exact tendsto_nhds_unique h (tendsto_const_nhds.congr'
    (.of_forall fun N ↦ (sum_zero A v he hr N).symm))

end Screen
end Admitted
end PMix.Reversal.Atlas
