module

public import PCoeff.Scaled
public import PCoeff.Thicken

/-! # Partner sets for active and inactive branches -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {P : Law ι} {Q : Law κ} {y : ι → Space d} {t : κ → ℝ} {r s R A J τ : ℝ}

variable {γ : Type*} [Fintype γ] {T : Law γ} {v : γ → Space d}
variable {C S b H U B V : ℝ} {m : ℕ} {D : γ → ι → ι → ℝ}


def extent (U : ℝ) := 4*U+3

def costScale (d : ℕ) (C U : ℝ) := tubeFactor d (2*C) (extent U)

theorem extent_pos (hU : 0 ≤ U) : 0 < extent U := by unfold extent; positivity

theorem costScale_nn (d : ℕ) (hc : 0 < C) (hu : 0 ≤ U) : 0 ≤ costScale d C U := by
  unfold costScale tubeFactor tubeCost errors extent
  positivity

theorem spread_nn (d : ℕ) (hh : 1 ≤ H) (hu : 0 ≤ U) : 0 ≤ spreadCost d H U := by
  have he := zero_lt_one.trans_le hh
  unfold spreadCost widen
  positivity

omit [Fintype ι] in
theorem thick_norm (Y : Slice y H U) (i : ι × Fin m) : ‖thicken y time i‖ ≤ 2*U := by
  have h := time_mem i.2
  rw [thicken,norm_smul,Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans h.1)]
  exact mul_le_mul h.2 (Y.bounded _) (norm_nonneg _) (by norm_num)

omit [Fintype ι] [Fintype γ] in
theorem thicken_tubes (hd : 1 ≤ d) (hC : 0 < C) (hS : 0 < S) (hb : b ∈ Set.Ioc (0:ℝ) 1)
    (hr : r ≤ b) (Y : Slice y H U) (W : Slice v H U) (a : γ × Fin m)
    (hu : ∀ a i j, D a i j ∈ Set.Icc (0:ℝ) 1)
    (hs : ∀ a i j, D a i j = D a j i)
    (act : ∀ a, (∀ i j, D a i j = 0) ∨ Nonempty (Branch y (v a) (D a) C S b)) :
    Tubes (fun i j ↦ D a.1 i.1 j.1) (thicken y (@time m)) (thicken v time a) (extent U)
      (costScale d C U * S^d*b^(d-1)) r := by
  have hh : ∀ i : ι × Fin m,
      ‖thicken v time a‖ + ‖thicken y time i‖ + 2*r + 1 ≤ extent U := by
    intro i
    unfold extent
    linarith only [thick_norm Y i,thick_norm W a,hr,hb.2]
  rcases act a.1 with h | hM
  · refine ⟨fun _ _ ↦ hu _ _ _,fun _ _ ↦ hs _ _ _,hh,fun _ ↦
      ⟨∅,MeasurableSet.empty,by simp,?_,?_⟩⟩
    · rw [measureReal_empty]
      exact mul_nonneg (mul_nonneg (costScale_nn _ hC Y.un) (pow_pos hS _).le)
        (pow_pos hb.1 _).le
    exact fun i j _ _ _ hij ↦ (hij (h i.1 j.1)).elim
  exact ((Classical.choice hM).scaled hC hS a.2).tubes hd (by positivity) hS hb (extent_pos Y.un).le hr hh
    (fun i j ↦ hu a.1 i.1 j.1) (fun i j ↦ hs a.1 i.1 j.1)

end Radial

end PMix.Fixed
