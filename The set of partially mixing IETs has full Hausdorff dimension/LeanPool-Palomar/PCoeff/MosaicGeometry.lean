module

public import PCoeff.MosaicSweep

/-! # Endpoint displacements in a bottom sweep -/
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

namespace Sweep
variable (h : Sweep p w i L l)
include h


theorem other (hj : j ≠ i) (x : Fin k → ℝ) : (product ℝ l *ᵥ x) j = x j := by
  simp [h.shear,atom,hj]

theorem head (x : Fin k → ℝ) (j) :
    position p.bottom (product ℝ l *ᵥ x) j = position p.bottom x j := by
  obtain ⟨B,hb⟩ := h.last
  have hn := h.rail.ok.2.1
  have hj := (h.rail.ok.2.2 j).2
  rw [hb] at hn hj ⊢
  exact head_position hn (fun _ hji ↦ h.other hji x) j hj

theorem total (x : Fin k → ℝ) :
    (∑ j, (product ℝ l *ᵥ x) j) = (∑ j, x j) + spanLen (L++[w]) x := by
  rw [← h.rear,← h.rear x,tip,h.head,h.shear,tip]
  simp [atom,add_assoc]

theorem column (j : Fin k) : product ℝ l *ᵥ atom j =
    atom j + (if j ∈ L++[w] then (1:ℝ) else 0) • atom i := by
  rw [h.shear,coef (List.nodup_cons.mp h.suffix).2]

theorem front (x : Fin k → ℝ) (j : Fin k) :
    position p.top (product ℝ l *ᵥ x) j = position p.top x j +
      if j ∈ L++[w] then spanLen (L++[w]) x else 0 := by
  have he := atom_jump h.walk h.rail.ok (y := x) rfl j
  rw [h.column,dotProduct_add,dot_atom,dotProduct_smul,dot_atom,smul_eq_mul,
    h.shift,Rows.jump,Rows.jump,h.head] at he
  have ha : spanLen (L++[w]) (product ℝ l *ᵥ x) = spanLen (L++[w]) x :=
    spanLen_congr fun a ha ↦ h.other (fun h' ↦ (List.nodup_cons.mp h.suffix).1 (h' ▸ ha)) x
  rw [ha] at he
  split_ifs at * <;> linarith

end Sweep

end Mosaic

end PMix.Fixed
