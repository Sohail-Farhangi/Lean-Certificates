module

public import PCoeff.MosaicRotate
public import PCoeff.MosaicWinner
public import PCoeff.MosaicBill

/-! # Top rotations with no repeated loser -/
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


structure Whirl (p q : Rows (Fin k)) (w : Fin k) (l : List (Arrow (Fin k))) : Prop where
  left : Rail p w
  right : Rail q w
  same : p.top = q.top
  walk : Walk p l q
  run : ∃ A, A.Nodup ∧ w ∉ A ∧ l = arrows .top w A
namespace Whirl
variable (h : Whirl p q w l)
include h

theorem other (hi : i ≠ w) (x : Fin k → ℝ) :
    (product ℝ l *ᵥ x) i = x i := by
  obtain ⟨_,_,_,rfl⟩ := h.run
  exact run_other _ hi _ _

theorem winner (e) (he : e ∈ l) : e.winner = w := by
  obtain ⟨_,_,_,rfl⟩ := h.run
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp he
  rfl

theorem front (x : Fin k → ℝ) (j : Fin k) :
    position p.top (product ℝ l *ᵥ x) j = position q.top x j := by
  obtain ⟨A,ht⟩ := h.right.top
  have hn := h.right.ok.1
  have hj := (h.right.ok.2.2 j).1
  rw [h.same,ht]
  rw [ht] at hn hj
  exact head_position hn (fun _ hi ↦ h.other hi x) j hj

theorem turns (hx : ∀ i, 0 < x i) (hd : 2*d ≤ x w)
    (hi : i ≠ w) (ha : a ∈ Ico 0 d) (v : Fin k → ℝ) :
    turn p (product ℝ l *ᵥ x) (product ℝ l *ᵥ v) d i a ↔ turn q x v d i a := by
  apply rotate_turn h.left h.right h.walk hx rfl hd ha hi (h.front _ _)
  obtain ⟨A,hn,hw,rfl⟩ := h.run
  rw [run_apply _ hw,coef hn]
  split <;> simp

end Whirl

end Mosaic

end PMix.Fixed
