module

public import PCoeff.EdgePower
public import PCoeff.EdgeScale
public import PCoeff.ConeAct

/-! # A score at the split yields a covering test before induction -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Edge
open PMix.Rauzy Suspend PMix.Fixed.Clock Matrix Finset
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {x y z τ : Fin k → ℝ} {a b t : ℝ} {i j : Fin k} {G : Set ℝ}

variable {u w : List (Fin k)} {v : Fin k → ℝ}

variable {s : ℝ} {L : List (Fin k)}


open PMix.Fixed.Clock.Score
variable {D : Finset (List (Fin k))} {B : ℝ}

theorem high_undo (h : Walk p l q) (hp : p.Valid) (hz : z ∈ baseSet p)
    (hh : B * (height q (act q l z) ⬝ᵥ x) ≤ value q x (act q l z) v s) :
    B * (height p z ⬝ᵥ (product ℝ l *ᵥ x)) ≤ value q x (undo l z) v s := by
  have ht : 0 < total q (undo l z) :=
    lt_of_lt_of_le (by rw [hz.2]; norm_num) (total_mono h hp hz.1)
  rw [transport_area h hp]
  change B * (row q ((total q (undo l z))⁻¹ • undo l z) ⬝ᵥ x) ≤
    value q x ((total q (undo l z))⁻¹ • undo l z) v s at hh
  rw [map_smul,smul_dotProduct,smul_eq_mul,value_scale,mul_left_comm] at hh
  exact (mul_le_mul_iff_right₀ (inv_pos.mpr ht)).mp hh

theorem before (h : Walk p l q) (hp : Standard p) (hz : z ∈ baseSet p)
    (hx : ∀ i, 0 < x i) (hs : ∀ i, |s| ≤ x i) (he : s = q.jump x ⬝ᵥ v)
    (hd : ∀ w, w ∈ D ↔ w ∈ eligible p (product ℝ l *ᵥ v))
    (hh : B * (height q (act q l z) ⬝ᵥ x) ≤ value q x (act q l z) v s) :
    B * (height p z ⬝ᵥ (product ℝ l *ᵥ x)) ≤
      power p D (product ℝ l *ᵥ x) (height p z) + |s| := by
  have hw : Widths l (product ℝ l *ᵥ x) x := h.width_iff.mpr ⟨hx,rfl⟩
  have hy := fun i ↦ (hx i).trans_le (width_mono hw i)
  have hc := conserve h hp.1 hw (undo l z) v hs
  rw [cancel h] at hc
  refine (high_undo h hp.1 hz hh).trans (hc.ge.trans ?_)
  have hb := (sandwich hp.1 hy hz.1 (product ℝ l *ᵥ v) s).2
  rw [eq_power hp hy (he.trans (transport_jump h hp.1 _ _).symm) hd,hz.2,one_mul] at hb
  exact hb

end Edge

end PMix.Fixed
