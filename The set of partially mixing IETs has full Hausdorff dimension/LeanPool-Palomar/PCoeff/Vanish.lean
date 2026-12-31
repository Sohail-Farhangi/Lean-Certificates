module

public import PCoeff.Charge
public import PCoeff.Steps

/-! # Vanishing of the safe mass for fast components -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Rare

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

open Pressure
variable {ι : Type*} {W : Window ι X} {j n : ℕ} {C q δ : ℝ}


theorem force_zero {f g : ℝ → ℝ} {A : ℝ}
    (hf : ∀ u, 0 ≤ f u) (hg : Tendsto g (𝓝[>] 0) atTop)
    (h : ∀ᶠ u in 𝓝[>] (0:ℝ), g u * f u ≤ A) :
    Tendsto f (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun b hb ↦ Eventually.of_forall fun u ↦ hb.trans_le (hf u),?_⟩
  intro b hb
  filter_upwards [h,hg.eventually (eventually_gt_atTop (A/b)),
    hg.eventually (eventually_gt_atTop 0)] with u hu hu' hp
  exact lt_of_mul_lt_mul_left (hu.trans_lt ((div_lt_iff₀ hb).mp hu')) hp.le

theorem accelerate {q d : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hq : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < q u)
    (hd : Tendsto (fun u ↦ d u / q u) (𝓝[>] 0) atTop) :
    Tendsto (fun u ↦ (steps 1 q u:ℝ)*(a*d u)) (𝓝[>] 0) atTop := by
  refine tendsto_atTop.2 fun b ↦ ?_
  filter_upwards [hq,hd.eventually (eventually_ge_atTop (b/a)),
    hd.eventually (eventually_ge_atTop 0)] with u hu hb he
  have hx : 1 ≤ (steps 1 q u:ℝ)*q u := by
    rw [steps,Nat.cast_add,Nat.cast_one]
    exact ((div_lt_iff₀ hu).mp (Nat.lt_floor_add_one (1 / q u))).le
  have hh := (div_le_iff₀' ha).mp hb
  have h' := le_mul_of_one_le_left (mul_nonneg ha.le he) hx
  refine (hh.trans h').trans_eq ?_
  field_simp

variable {G : Gauge ι} {L : ℝ → Window ι X} {J : ℝ → Set (Word ι 1)} {q : ℝ → ℝ}

theorem Volumes.vanish (V : Volumes μ G L) (hq : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < q u)
    (h : ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ i, MeasurableSet (deleted (L u) (J u) i))
    (hd : Tendsto (fun u ↦ G.mass (J u) G.b / q u) (𝓝[>] 0) atTop) :
    Tendsto (fun u ↦ μ.real (avoid (deleted (L u) (J u)) (steps 1 q u))) (𝓝[>] 0) (𝓝 0) := by
  refine force_zero (A := V.hi) (fun _ ↦ measureReal_nonneg) (accelerate V.pos hq hd) ?_
  exact h.mono fun u hu ↦ V.charge u (J u) hu _

end Rare
end PMix.Fixed
