module

public import PCoeff.MosaicDebt

/-! # Cancellation of the endpoint charge for each other label -/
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


theorem cancel (hx : ∀ i, 0 < x i) (hd : 0 ≤ d) (hD : d ≤ x w)
    (hj : j ≠ i) (v : Fin k → ℝ) :
    debt p w (product ℝ l *ᵥ x) (product ℝ l *ᵥ v) d L ⬝ᵥ
      (product ℝ l *ᵥ atom j) = debt p w x v d (i::L) j := by
  rw [h.column,dotProduct_add,dot_atom,dotProduct_smul,dot_atom,smul_eq_mul,
    h.winner_debt hx,debt,debt,h.two_masses hx hj]
  simp only [List.mem_cons,hj,false_or]
  by_cases hj' : j ∈ L
  · have hn : j ∈ L++[w] := List.mem_append_left _ hj'
    simp only [hj',hn,ite_true,one_mul,gate]
    linarith only [h.push_mass hx hd hD v]
  by_cases he : j = w
  · subst j
    simp only [hj',ite_false,show w ∈ L++[w] by simp,ite_true,one_mul,tip,h.rail.last_eq]
    ring
  have hn : j ∉ L++[w] := by simp [hj',he]
  have hh : tip p.top (product ℝ l *ᵥ x) j = tip p.top x j := by
    rw [tip,h.front,ite_eq_right hn,add_zero,h.other hj,tip]
  have hc := common_mass h.walk h.rail.ok ((h.walk.width_iff (x := product ℝ l *ᵥ x)).mpr ⟨hx,rfl⟩) (tip_le h.rail.ok.1 (fun a ↦ (h.rail.ok.2.2 a).1) hx j) v d
  simp only [hj',hn,ite_false,zero_mul,add_zero,hh,hc]

end Sweep

end Mosaic

end PMix.Fixed
