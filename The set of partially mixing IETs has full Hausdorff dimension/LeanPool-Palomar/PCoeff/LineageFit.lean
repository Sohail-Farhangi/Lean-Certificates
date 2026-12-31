module

public import PMix.AllWindows
public import PMix.StageAttains

/-! # Growth and frequency assumptions without full integral independence -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Lineage

open PMix.Wedge PMix.Window PMix.Tree Matrix
open scoped Matrix
variable {k : ℕ} {ι : Type*} {A : ι → Square k} {h : Row k} {δ : ℝ}
    {ω : ℕ → ι} {D : Settings A}


structure Growth (A : ι → Square k) (δ : ℝ) : Prop where
  pos : 0 < δ
  dim : 4 ≤ k
  adm : ∀ i, Admissible δ (A i)
  grows : ∀ i j, 2 ≤ total ((A i).row j)

structure Fit (D : Settings A) (δ : ℝ) (h : Row k) (ω : ℕ → ι) : Prop where
  rich : Growth A δ
  lattice : ∀ i, LatticeAction (A i)
  dir : Direction δ h
  bands : ∀ᶠ n : ℕ in atTop, ∀ b : ℕ, ∀ t ∈ band D.B (height A h ω b),
    D.a*n < ((hits (height A h ω) D.η t b n).card:ℝ)
  initial_compact : ∀ {ε : ℝ}, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Icc ε (1-ε),
    D.a*n < ((hits (height A h ω) D.η t 0 n).card:ℝ)

theorem Fit.at_height (r : Fit D δ h ω) (b : ℕ) :
    Direction δ (height A h ω b) := r.dir.image (Admissible.words r.rich.adm _)

open Finset
theorem geometric_growth (ha : Growth A δ) (hh : Direction δ h) (w : List ι) :
    2^w.length * total h ≤ total (h ᵥ* multiply A w) := by
  induction w generalizing h with
  | nil => simp [multiply]
  | cons i w ih =>
    have he : 2 * total h ≤ total (h ᵥ* A i) := by
      rw [total_vec,total,mul_sum]
      exact sum_le_sum fun j _ ↦ by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (ha.grows i j) (hh.nonneg j)
    change 2^(w.length+1) * total h ≤ total (h ᵥ* (A i * multiply A w))
    rw [pow_succ,mul_assoc,← vecMul_vecMul]
    exact (mul_le_mul_of_nonneg_left he (by positivity)).trans (ih (hh.image (ha.adm i)))


end PMix.Lineage
