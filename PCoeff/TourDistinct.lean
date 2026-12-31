module

public import PCoeff.TourPrivate
public import PCoeff.TourBand

/-! # Certifying separation on a closed positive cylinder -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Order
open PMix.Rauzy
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {l : List (Arrow (Fin k))} {x : Fin k → ℝ} {u : ℝ} {a b i : Fin k}
  {A B V W : List (Fin k)}

open Matrix Finset
open scoped Matrix
variable {j : Fin k} {v : List (Arrow (Fin k))}

open PMix.Fixed.Suspend
variable {s : Side} {y z : Fin k → ℝ}


open PMix.SectionMap

theorem privateWidth.smul (h : privateWidth p b x) (hu : 0 < u) :
    privateWidth p b (u • x) := by
  constructor
  · rw [Suspend.up,position_smul,Pi.smul_apply,smul_eq_mul]
    exact mul_lt_mul_of_pos_left h.1 hu
  intro i j a c hi h'
  simp only [Suspend.up,position_smul,← mul_sub] at h'
  exact h.2 _ _ _ _ hi (mul_left_cancel₀ hu.ne' h')

def Distinct (p : Rows (Fin k)) (b : Fin k) (x : Fin k → ℝ) (d : ℝ) :=
  (∀ i, d ≤ x i) ∧ Suspend.up p x b + d ≤ x b ∧
    ∀ i j a c, i ≠ j → |diff p i j x - diff p a c x| < d → i = a ∧ j = c

theorem uniform_positive {S : Set (Fin k → ℝ)} (hc : IsCompact S) (hn : S.Nonempty)
    (f : (Fin k → ℝ) → ℝ) (hf : Continuous f) (hp : ∀ x ∈ S, 0 < f x) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ x ∈ S, d ≤ f x := by
  obtain ⟨x,hx,hmin⟩ := hc.exists_isMinOn hn hf.continuousOn
  filter_upwards [(eventually_lt_nhds (hp x hx)).filter_mono nhdsWithin_le_nhds] with d hd
  exact fun y hy ↦ hd.le.trans (hmin hy)

end Order

end PMix.Fixed
