module

public import PCoeff.RelayCredit
public import PCoeff.RankSum
public import PCoeff.MosaicPreserves

/-! # Averaging the comparison of orbit counts -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed



namespace RankBand
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
open scoped Matrix
variable {k n m l : ℕ} {p : Rows (Fin k)} {x z f : Fin k → ℝ} {i j : Fin k}
  {a b c d r s t u v y : ℝ} {T : ℝ → ℝ} {U V : List (Fin k)}


namespace Relay
variable {j o h : ℕ} {g v : Fin k → ℝ} {e : ℝ}

open scoped Classical
variable {G : Set ℝ} {P : ℝ → ℝ} {K : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]

theorem visits (hT : MeasurePreserving T μ μ) (hg : MeasurableSet G)
    (j m : ℕ) : Integrable (fun a ↦ count G T (T^[j] a) m) μ ∧
    (∫ a, count G T (T^[j] a) m ∂μ) = m * μ.real G := by
  let S (i : ℕ) := T^[i+j] ⁻¹' G
  have hs (i) : MeasurableSet (S i) := hg.preimage (hT.iterate _).measurable
  have ht (i) : μ.real (S i) = μ.real G := (hT.iterate _).measureReal_preimage hg.nullMeasurableSet
  have he (a : ℝ) : count G T (T^[j] a) m =
      ∑ i ∈ Finset.range m, (S i).indicator (fun _ ↦ (1:ℝ)) a := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [S,Set.indicator,Set.mem_preimage,Function.iterate_add_apply]
  have hi (i) : Integrable ((S i).indicator (fun _ ↦ (1:ℝ))) μ :=
    (integrable_const _).indicator (hs i)
  simp_rw [he]
  refine ⟨integrable_finsetSum _ (fun i _ ↦ hi i),?_⟩
  rw [integral_finsetSum _ (fun i _ ↦ hi i)]
  calc
    _ = ∑ _i ∈ Finset.range m, μ.real G := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact (show (∫ a, (S i).indicator (fun _ ↦ (1:ℝ)) a ∂μ) = μ.real (S i)
        from integral_indicator_one (hs i)).trans (ht i)
    _ = _ := by simp

theorem pay_eq (hd : 0 ≤ d) (T : ℝ → ℝ) (e a : ℝ) (m : ℕ) :
    pay T e d a m = count (Ioc (e-d) e) T (T^[1] a) m := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Function.iterate_add_apply]
  simp only [Set.indicator,Set.mem_Ioc,band,probe]
  split_ifs <;> grind

theorem Account.mean (ha : Account G T P e d) (hd : 0 ≤ d) (hK : 0 ≤ K)
    (hb : ∀ a ∈ G, P a ∈ Icc (-K) K)
    (hT : MeasurePreserving T μ μ) (hg : MeasurableSet G) :
    μ.real G ≤ μ.real (Ioc (e-d) e) := by
  refine eliminates (K:=μ.real univ * (K+K+1)) ?_
  intro m
  obtain ⟨h₁,h₂⟩ := visits hT hg 0 m
  obtain ⟨h₃,h₄⟩ := visits hT (show MeasurableSet (Ioc (e-d) e) from measurableSet_Ioc) 1 m
  rw [← h₂,← h₄]
  have h₅ := (integrable_const (μ:=μ) (K+K+1)).add h₃
  rw [← smul_eq_mul,← integral_const,← integral_add (integrable_const _) h₃]
  apply integral_mono h₁ h₅
  intro a
  have hr (i : ℕ) (_ : i < m) (h : T^[i] a ∈ G) :
      P (T^[i] a) ≤ K + pay T e d a i :=
    (hb _ h).2.trans (le_add_of_nonneg_right (pay_nn _ hd _ _ _))
  have h := ha.credit hd (fun a hh ↦ (hb a hh).1) (by linarith : -K-1 ≤ K) hr
  rw [pay_eq hd] at h
  simp only [Pi.add_apply,Function.iterate_zero_apply]
  linarith only [h]

end Relay
end RankBand
end PMix.Fixed
