module

public import PCoeff.TourFlags
public import PCoeff.SourceFloor

/-! # Placing all the interior seams in one band -/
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


def Band (p : Rows (Fin k)) (a b : Fin k) (x : Fin k → ℝ) (u : ℝ) :=
  (∀ i, i ≠ a → Suspend.up p x i ∈ Set.Icc (4*u) (5*u)) ∧
  (∀ i, i ≠ b → 4*u ≤ dn p x i)

theorem Band.scale (h : Band p a b x u) {t : ℝ} (ht : 0 < t) :
    Band p a b (t • x) (t*u) := by
  constructor
  · intro i hi
    rw [Suspend.up,position_smul]
    obtain ⟨h₁,h₂⟩ := h.1 i hi
    unfold Suspend.up at h₁ h₂
    constructor <;> linarith [mul_le_mul_of_nonneg_left h₁ ht.le,
      mul_le_mul_of_nonneg_left h₂ ht.le]
  intro i hi
  have he := h.2 i hi
  unfold dn at he ⊢
  rw [position_smul]
  linarith [mul_le_mul_of_nonneg_left he ht.le]

theorem Axis.band {n : ℕ} (h : Axis p a b A B) (hl : growsAt p b (B++[a]) n l)
    (hv : growsAt p a (A++[b]) 1 v) (hx : x ∈ baseSet p)
    (hn : 8 ≤ n * Suspend.up p x b) :
    Band p a b (undo (l++v) x) (n * Suspend.up p x b / 4) := by
  rw [undo_append hl.1 hv.1]
  obtain ⟨h₁,h₂⟩ := h.inv_top hl x
  obtain ⟨h₃,h₄⟩ := h.inv_bot hv (undo l x)
  constructor
  · intro i hi
    rw [h₃ _ hi,h₁ _ hi,h₂ _ h.2.1]
    constructor
    · linarith only [hx.1.1 i,hx.1.2 a]
    linarith only [hn,hx.2,(up_le hx.1 i).trans (height_le hx.1 i),
      (dn_le hx.1 a).trans (height_le hx.1 a)]
  intro i hi
  rw [h₄ _ hi,h₂ _ hi]
  linarith only [hx.1.2 i]

end Order

end PMix.Fixed
