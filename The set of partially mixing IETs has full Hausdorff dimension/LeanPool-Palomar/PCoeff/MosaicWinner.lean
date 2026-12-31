module

public import PCoeff.MosaicBounds

/-! # Conservation along runs when only the winning label is long -/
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


theorem single_winner (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y)
    (hl : ∀ e ∈ l, e.winner = w) (hd : |d| ≤ y w) (z v : Fin k → ℝ) :
    value p x (product ℝ l *ᵥ z) (product ℝ l *ᵥ v) d = value q y z v d := by
  induction h generalizing x with
  | nil => rw [hw.2]; simp [product]
  | @cons p r q e l he h ih =>
    obtain ⟨u,hu,hw⟩ := hw
    have hm : |d| ≤ u e.winner := by rw [hl _ List.mem_cons_self]; exact hd.trans (width_mono hw _)
    rw [show product ℝ (e::l) = e.matrix ℝ * product ℝ l by rfl,← mulVec_mulVec,
      ← mulVec_mulVec,single he hp hu _ _ hm]
    exact ih (he.valid hp) hw fun j hj ↦ hl j (List.mem_cons_of_mem _ hj)

theorem head_position (hn : (A++[w]).Nodup) (hx : ∀ i, i ≠ w → x i = y i)
    (i : Fin k) (hi' : i ∈ A++[w]) : position (A++[w]) x i = position (A++[w]) y i := by
  have hz (j) (hj : j ∈ A) := hx j (fun e ↦ hn.disjoint hj (by simp [e]))
  by_cases hi : i ∈ A
  · rw [position_in _ _ hi,position_in _ _ hi,position_congr hz]
  rw [position_out _ _ hi,position_out _ _ hi,spanLen_congr hz]
  have he : i = w := by simpa using (List.mem_append.mp hi').resolve_left hi
  simp [position,he]

end Mosaic

end PMix.Fixed
