module

public import Sharp.Stationary
public import Sharp.NormalSum
public import Sharp.Tail

/-! # Gaussian exceedances and the uniform ratio limit -/

@[expose] public section

noncomputable section
open Real MeasureTheory ProbabilityTheory Set Filter Topology

namespace Sharp

variable {G : Type} [AddGroup G] {c : G → ℝ} {μ : Measure (G → ℝ)}
  {a u : ℝ}

def exceed (u : ℝ) : Set (G → ℝ) := (fun x => x 0) ⁻¹' Ioi u

theorem measurable_exceed (u : ℝ) : MeasurableSet (exceed (G := G) u) :=
  (measurable_pi_apply _) measurableSet_Ioi

theorem Joint.exceed_lower (hj : Joint c μ) (hc : Covariance c) (hu : 1 ≤ u) :
    tailLower u ≤ μ.real (exceed u) := by
  rw [exceed, (hj.coordinate hc 0).measureReal_preimage measurableSet_Ioi.nullMeasurableSet]
  exact std_tail hu

theorem Joint.pair_sum (hj : Joint c μ) (hc : Covariance c) {r : G} (hr : c r = -a) :
    MeasurePreserving (fun x : G → ℝ => x r + x 0) μ
      (gaussianReal 0 (Real.toNNReal (2*(1-a)))) := by
  let v : Bool → G := fun b => if b then r else 0
  have h := (sum_law (hc.psd v) true false).comp (hj v)
  have he : covMat c v true true + 2 * covMat c v true false + covMat c v false false =
      2*(1-a) := by simp [v,hc.norm,hr]; ring
  rw [he] at h
  exact h

theorem Joint.exceed_upper [IsProbabilityMeasure μ] (hj : Joint c μ)
    (hc : Covariance c) {r : G} (hr : c r = -a) (ha : a < 1) (hu : 1 ≤ u) :
    corr μ (exceed u) (shift r) ≤ tailUpper (2/(1-a)) u := by
  have h : exceed u ∩ shift r ⁻¹' exceed u ⊆ (fun x : G → ℝ => x r + x 0) ⁻¹' Ioi (2*u) := by
    intro x hx
    change u < x 0 ∧ u < x (0+r) at hx
    rw [zero_add] at hx
    change 2*u < x r + x 0
    linarith
  refine (measureReal_mono (μ := μ) h).trans ?_
  rw [(hj.pair_sum hc hr).measureReal_preimage measurableSet_Ioi.nullMeasurableSet]
  exact sum_tail ha hu

variable {I : Type*} {E : Set I} {q t : ℝ}

theorem tail_sup_limit (hE : E.Nonempty)
    (m : ℝ → ℝ) (p : ℝ → I → ℝ) (hm : ∀ u ≥ 1, tailLower u ≤ m u)
    (hp : ∀ u ≥ 1, ∀ r ∈ E, 0 ≤ p u r ∧ p u r ≤ tailUpper q u)
    (ht : 0 ≤ t) (ht' : t < q) :
    Tendsto (fun u => sSup ((fun r => p u r / m u ^ t) '' E)) atTop (𝓝 0) := by
  have he : ∀ᶠ u : ℝ in atTop,
      0 ≤ sSup ((fun r => p u r / m u ^ t) '' E) ∧
      sSup ((fun r => p u r / m u ^ t) '' E) ≤ tailUpper q u / tailLower u ^ t := by
    filter_upwards [eventually_ge_atTop 1] with u hu
    have hl := tailLower_pos hu
    have hm' := hl.trans_le (hm u hu)
    have hu' : tailUpper q u / tailLower u ^ t ∈
        upperBounds ((fun r => p u r / m u ^ t) '' E) := by
      rintro _ ⟨r,hr,rfl⟩
      exact (div_le_div_of_nonneg_right (hp u hu r hr).2 (by positivity : 0 ≤ m u ^ t)).trans
        (div_le_div_of_nonneg_left (exp_pos _).le (by positivity)
          (Real.rpow_le_rpow hl.le (hm u hu) ht))
    obtain ⟨r,hr⟩ := hE
    exact ⟨le_csSup_of_le ⟨_,hu'⟩ (mem_image_of_mem _ hr)
      (div_nonneg (hp u hu r hr).1 (by positivity)),
      csSup_le ⟨_,mem_image_of_mem _ hr⟩ hu'⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tail_ratio ht') (he.mono fun _ h => h.1) (he.mono fun _ h => h.2)

end Sharp
