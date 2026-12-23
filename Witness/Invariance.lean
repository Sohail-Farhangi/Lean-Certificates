module
public import Witness.BadMeasure
public import Witness.ChangeVector
/-! Approximate scalar returns across arbitrarily high aligned stages
force exact invariance. There is no assumption on the modulus of
continuity or distribution of the limiting vector. -/
@[expose] public section
noncomputable section
namespace Witness.Tower.Plan
open MeasureTheory Filter Set
open scoped Topology
variable {X : Type*} [MeasurableSpace X] {C : Clock X}
  {B : Plan C} {T : ℕ → Tile} {ε : ℕ → ℝ} {η : ℝ}

def towerU (B : Plan C) (T : ℕ → Tile) : Rep (Lp ℂ 2 C.law) :=
  (B.system T).koopmanRep

def ReturnsAtLags (B : Plan C) (T : ℕ → Tile) (x : Lp ℂ 2 C.law) : Prop :=
  ∀ (k : ℕ) (e : ℝ), 0 < e → ∃ j n z, k ≤ j ∧ B.AtLag T j n ∧ ‖z‖ = 1 ∧
     ‖B.towerU T (atTime n) x - (z : ℂ) • x‖ < e

theorem invariant (hr : SpaceRoom C T ε η) {x : Lp ℂ 2 C.law}
    (hx : B.ReturnsAtLags T x) : B.towerU T step x = x := by
  let U := B.towerU T
  obtain ⟨u,k,f,hu,hf,he⟩ := B.approximate x
  choose j n z hj hlag hz hb using fun i =>
    hx (max i (k i)) _ (hr.heights.positive i)
  have hjt : Tendsto j atTop atTop :=
    tendsto_atTop_mono (fun i => (le_max_left _ _).trans (hj i)) tendsto_id
  have ht := tendsto_change hu hr.heights.sum.tendsto_atTop_zero hz
    (U := U) (g := fun i => atTime (n i)) hb
  have ha := (bad_measure (B.system T) he (fun i => atTime (n i)) z).mp
    (tendstoInMeasure_of_tendsto_Lp ht)
  have hs : Tendsto (fun i => U step (u i) - (1 : ℂ) • (u i)) atTop (𝓝 (U step x - x)) := by
    simp only [one_smul]
    exact (((U step).continuous.tendsto _).comp hu).sub hu
  apply sub_eq_zero.mp
  apply Lp.ext
  refine tendstoInMeasure_ae_unique (tendstoInMeasure_of_tendsto_Lp hs) ?_
  refine (bad_measure (B.system T) he (fun _ => step) (fun _ => 1)).mpr ?_
  intro δ hd
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun i => ?_)
    (show Tendsto (fun i => 3/(C.P (j i) : ℝ) + 512*(B.system T).measure.real
      (Bad (B.system T) (f i) (atTime (n i)) (z i) (δ/2))) atTop (𝓝 0) from ?_)
  · have h := comparison hr ((hf i).higher (le_max_right _ _ |>.trans (hj i)))
      (hlag i) (z i) (δ/2)
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h
    exact h
  · simpa only [Function.comp_def,mul_one_div,mul_zero,add_zero] using
      ((hr.heights.sum.tendsto_atTop_zero.comp hjt).const_mul 3).add
      ((ha _ (half_pos hd)).const_mul 512)
end Witness.Tower.Plan
