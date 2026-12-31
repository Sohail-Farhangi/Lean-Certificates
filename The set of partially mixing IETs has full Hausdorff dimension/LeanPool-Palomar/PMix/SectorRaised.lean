module

public import PMix.SectorTours
public import PMix.SectorVertices

/-! # A window where all outgoing horizontal germs are well inside their tiles -/
@[expose] public section
noncomputable section
namespace PMix.Reversal
open Matrix Finset PMix.Rauzy
open scoped Matrix

namespace Roof
variable {n : ℕ} (r : Fin (n+1) → ℝ)


def raised (m : ℕ) (a : ℕ → ℝ) (i : ℕ) :=
  if i = 0 then 0 else if i = n + 1 then a i - r (Fin.last n)
    else a i + m * r 0

theorem raised_valid {a : ℕ → ℝ} (h : Vertices r a) (hn : 0 < n) (m : ℕ) :
    Vertices (r ᵥ* product ℝ (tours n m)) (raised r m a) := by
  refine ⟨by simp [raised],?_⟩
  intro i
  rw [update r hn,h.roof i]
  have hkt : i.val ≠ n + 1 := i.isLt.ne
  have he : (0 : Fin (n+1)) < i ↔ i.val ≠ 0 := by
    change 0 < i.val ↔ _
    omega
  have he' : i < Fin.last n ↔ i.val+1 ≠ n+1 := by
    change i.val < n ↔ _
    omega
  simp only [raised,Nat.succ_ne_zero,ite_false,ite_true,he,he',hkt]
  by_cases hz : i.val = 0
  · rw [hz]
    simp [h.zero,hn.ne']
    ring
  by_cases hl : i.val+1 = n+1
  · simp [hz,hl]
  simp [hz,show i.val ≠ n from by omega]
  ring

/-- All inner vertices are well above the horizontal section as
seen from both sides. They all lie in a single narrow height band. -/
structure Room (k : ℕ) (a : ℕ → ℝ) (D : ℝ) : Prop where
  pos : 0 < D
  above : ∀ i, 0 < i → i < k → D ≤ a i
  below : ∀ i, 0 < i → i < k → D ≤ a i - a k
  close : ∀ i j, 0 < i → i < k → 0 < j → j < k → |a i - a j| < D / 8

theorem raised_inner {a : ℕ → ℝ} {i : ℕ} (hi : 0 < i) (hi' : i < n+1) (m : ℕ) :
    raised r m a i = a i + m * r 0 := by
  simp [raised,hi.ne',hi'.ne]

end Roof
end PMix.Reversal
