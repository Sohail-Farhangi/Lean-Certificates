module

public import PCoeff.MosaicRail
public import PCoeff.EdgeScale

/-! # Entry and exit bounds for a marked comparison -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Mosaic
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock PMix.Fixed.Order Matrix Finset
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {x y z v τ : Fin k → ℝ} {a b t s d c : ℝ} {i j w : Fin k}
  {A B U V L : List (Fin k)} {m n : ℕ}


theorem Rail.entry (h : Rail p w) (hx : ∀ i, 0 < x i) (hd : d ≤ x w)
    (ha : a ∈ Ico 0 d) (i : Fin k) : position p.top x i + a ∈ base x := by
  rw [base,Set.mem_Ico,← h.last_eq x]
  exact ⟨add_nonneg (position_nonneg _ _ hx) ha.1,add_lt_add_of_le_of_lt
    (h.top_le hx i) (ha.2.trans_le hd)⟩

theorem Rail.exit (h : Rail p w) (hx : ∀ i, 0 < x i) (hd : d ≤ x w)
    (ha : a ∈ Ico 0 d) (hi : i ≠ w) : position p.bottom x i + a - d ∈ base x := by
  rw [base,Set.mem_Ico]
  exact ⟨by linarith only [ha.1,hd,h.bottom_le hx hi],
    by linarith only [ha.2,right_bound h.ok hx i]⟩

theorem dot_atom (x : Fin k → ℝ) (i : Fin k) : x ⬝ᵥ atom i = x i := by
  simp [dotProduct,atom]

theorem atom_jump (h : Walk p l q) (hp : p.Valid) (hy : x = product ℝ l *ᵥ y) (i) :
    p.jump x ⬝ᵥ (product ℝ l *ᵥ atom i) = q.jump y i := by
  rw [hy,transport_jump h hp,dot_atom]

theorem Rail.iet (h : Rail p w) (hx : ∀ i, 0 < x i) (ht : t ∈ piece p.top x w) :
    p.iet x t = t - position p.top x w := by
  rw [h.ok.iet_apply hx ht,h.start_eq]
  ring

end Mosaic

end PMix.Fixed
