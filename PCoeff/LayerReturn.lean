module

public import PCoeff.LayerPower

/-! # A multiple of the visit vector of a wide tower contains the primitive period -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

variable {v : Fin k → ℝ}

namespace Rank
open Finset
variable {m n : ℕ} {f g h u y : Fin n → ℝ} {A' B' : Fin n → Fin k}

variable {T : ℝ → ℝ} {P Q R : Fin (n+1) → ℝ}

variable {X Y : Fin k → ℝ}

variable {N : ℕ} {L : Fin (N+1) → ℝ} {D : Fin (n+1) → Fin k} {E : Fin (N+1) → Fin k}

variable {φ : Fin (N+1) ≃ Fin (n+1) × Fin m}


theorem primitive (h : Walk p l q) (hp : p.Valid) (hx : ∀ i, 0 < x i) (hw : Widths l x X)
    (he : q.jump X w = -d) (hd : 0 < d) (hm : 0 < m) (hl : m*d+d < X w)
    (hf : follows p x U t (t - m*d))
    (hv : vector U = (m:ℝ) • (product ℝ l *ᵥ Pi.single w 1)) :
    ∃ V, V ≠ [] ∧ follows p x V t (t-d) ∧ vector V = product ℝ l *ᵥ Pi.single w 1 := by
  have hX := (h.width_iff.mp hw).1
  let c := position q.top X w
  have hc : c ∈ piece q.top X w := ⟨le_rfl,lt_add_of_pos_right _ (hX _)⟩
  have hP := read_letter h hp hw hc
  unfold Rows.jump at he
  rw [(h.valid hp).iet_apply hX hc,he,← sub_eq_add_neg] at hP
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (itinerary_pos l w).ne'
  rw [← vector_one,← transported,← list_names hn] at hv ⊢
  exact reduce hp hx (deck_march hP hn) (tower_gap h hp hw hn) hd hm hl (deck_names hP hn) hf hv

end Rank

end Hinge

end Prism
end PMix.Fixed
