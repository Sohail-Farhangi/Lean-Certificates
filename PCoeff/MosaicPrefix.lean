module

public import PCoeff.MosaicMass

/-! # Restriction of the cumulative defect to the smaller base -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Mosaic
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {x y z v τ : Fin k → ℝ} {a b t s d c : ℝ} {i j w : Fin k}
  {A B U V L : List (Fin k)} {m n : ℕ}

variable {G F : Set ℝ}


def lost (p : Rows (Fin k)) (x v : Fin k → ℝ) (d : ℝ) := (good p x v (-d))ᶜ

theorem meas_lost (p : Rows (Fin k)) (x v : Fin k → ℝ) (d : ℝ) :
    MeasurableSet (lost p x v d) := (meas_good _ _ _ _).compl

theorem common_mass (h : Walk p l q) (hp : p.Valid) (hx : Widths l x y)
    (ha : a ≤ ∑ i, y i) (v : Fin k → ℝ) (d : ℝ) :
    mass (lost p x (product ℝ l *ᵥ v) d) a = mass (lost q y v d) a :=
  share_congr fun _ ht ↦ not_congr (common h hp hx ⟨ht.1,ht.2.trans_le ha⟩)

theorem tip_le (hn : L.Nodup) (hf : ∀ j, j ∈ L) (hx : ∀ i, 0 < x i) (i) :
    tip L x i ≤ ∑ j, x j := by
  obtain ⟨B,C,rfl,hi⟩ := List.eq_append_cons_of_mem (hf i)
  rw [← spanLen_full hn hf x,tip,position_at _ _ hi,spanLen_append]
  have hh := spanLen_nonneg C hx
  simp only [spanLen,List.map_cons,List.sum_cons] at hh ⊢
  linarith

end Mosaic

end PMix.Fixed
