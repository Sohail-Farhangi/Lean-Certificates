module

public import PCoeff.Cylinders
public import PCoeff.Comparison

/-! # Separated-cylinder decorrelation implies the gap estimate -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Rare

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

open Pressure
variable {ι : Type*} {W : Window ι X} {j n : ℕ} {C q δ : ℝ}

/-- Multiplicative decorrelation of cylinders on intervals with g free
coordinates in between. Both estimates apply to unions of cylinders. -/
structure Mixing (μ : Measure X) (L : X → ℤ → ι) (K : ℝ) (e : ℕ → ℝ) : Prop where
  pos : 1 ≤ K
  nonneg : ∀ i, 0 ≤ e i
  tends : Tendsto e atTop (𝓝 0)
  meas : ∀ {a b U}, Cylinder L a b U → MeasurableSet U
  bound : ∀ {a b c d U V}, Cylinder L a b U → Cylinder L c d V →
    b < c → μ.real (U ∩ V) ≤ K * μ.real U * μ.real V
  decorrelate : ∀ {a b c d U V} (g : ℕ), Cylinder L a b U → Cylinder L c d V →
    b + g < c → |μ.real (U ∩ V) - μ.real U * μ.real V| ≤ e g * μ.real V

variable {K κ : ℝ} {e : ℕ → ℝ}

theorem Mixing.close (M : Mixing μ W.letters K e) (i j : ℕ) :
    |μ.real (avoid (mark W j) (i-3*j) ∩ mark W j i) -
      μ.real (avoid (mark W j) (i-3*j)) * μ.real (mark W j i)| ≤
      e j * μ.real (mark W j i) := by
  by_cases hi : 3*j ≤ i
  · exact M.decorrelate j (cyl_avoid W (i-3*j) j) (cyl_mark W i j) (by omega)
  rw [Nat.sub_eq_zero_of_le (by omega : i ≤ 3*j),avoid_zero,univ_inter]
  simpa using mul_nonneg (M.nonneg j) (measureReal_nonneg (μ := μ) (s := mark W j i))

theorem Mixing.double (M : Mixing μ W.letters K e)
    (hz : ∀ i, μ.real (mark W 0 i) ≤ C*q) (j : ℕ) :
    ∀ i l, i < l → μ.real (mark W j i ∩ mark W j l) ≤ K*C^2*q^2 := by
  intro i l hil
  refine (measureReal_mono (inter_subset_inter (mark_zero W i j) (mark_zero W l j))).trans ?_
  refine (M.bound (cyl_mark W i 0) (cyl_mark W l 0) (by omega)).trans ?_
  rw [show K*C^2*q^2 = K*(C*q)*(C*q) by ring]
  have hK : 0 ≤ K := zero_le_one.trans M.pos
  have hh : 0 ≤ C*q := measureReal_nonneg.trans (hz i)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hz i) hK) (hz l)
    measureReal_nonneg (mul_nonneg hK hh)

theorem marked_rate
    (hr : ∀ i : ℕ, |μ.real {x | W.hit x i} - κ*q| ≤ δ*q)
    (ha : ∀ i, μ.real (ambig W j i) ≤ C*q) (i : ℕ) :
    |μ.real (mark W j i) - κ*q| ≤ (δ+C)*q := by
  have hb := (measureReal_mono (μ := μ) (mark_bound W i j)).trans (measureReal_union_le _ _)
  have hl := measureReal_mono (μ := μ) (mark_inc W i j)
  have hd := abs_le.mp (hr i)
  have hc := measureReal_nonneg.trans (ha i)
  apply abs_le.mpr
  constructor <;> linarith only [hb,hl,hd.1,hd.2,hc,ha i]

end Rare
end PMix.Fixed
