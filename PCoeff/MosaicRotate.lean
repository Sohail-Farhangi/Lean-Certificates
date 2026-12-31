module

public import PCoeff.MosaicBounds

/-! # Transport of a turn through an arbitrary top run -/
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


theorem rotate_turn (hp : Rail p w) (hq : Rail q w) (h : Walk p l q)
    (hy : ∀ i, 0 < y i) (he : x = product ℝ l *ᵥ y)
    (hd : 2*d ≤ y w) (ha : a ∈ Ico 0 d)
    (hi : i ≠ w) (ht : position p.top x i = position q.top y i)
    (hc : product ℝ l *ᵥ atom i = atom i ∨
      product ℝ l *ᵥ atom i = atom i + atom w) :
    turn p x (product ℝ l *ᵥ v) d i a ↔ turn q y v d i a := by
  have hw := (h.width_iff).mpr ⟨hy,he⟩
  have hx := hw.positive
  have hd' : d ≤ y w := by linarith [ha.1,ha.2]
  have h₁ := hq.entry hy hd' ha i
  have h₂ := hq.exit hy hd' ha hi
  have hz := atom_jump h hp.ok he i
  unfold turn
  rw [ht,← correspondence (v := v + atom i) h hp.ok hw h₁ h₂,mulVec_add]
  rcases hc with hc|hc
  · rw [hc,dot_atom,Rows.jump,Rows.jump,ht] at hz
    rw [hc,show position p.bottom x i = position q.bottom y i by linarith only [hz]]
  rw [hc,dotProduct_add,dot_atom,dot_atom,Rows.jump,Rows.jump,Rows.jump,hp.start_eq,ht] at hz
  let b := position p.bottom x i + a - d
  have hb : b = position p.top x w + (position q.bottom y i + a - d) := by
    unfold b; linarith only [hz]
  have hb' : b ∈ piece p.top x w := by
    rw [piece,Set.mem_Ico,hp.last_eq]
    exact ⟨by linarith only [hb,h₂.1],by unfold b; linarith only [right_bound hp.ok hx i,ha.2]⟩
  have hne : position q.top y i + a ≠ b := by
    have hg := hp.top_le hx i
    rw [ht] at hg
    exact ne_of_lt (by linarith only [hg,hb,ha.1,ha.2,hq.bottom_le hy hi,hd])
  have he' : p.iet x b = position q.bottom y i + a - d := by
    rw [hp.iet hx hb']; linarith only [hb]
  rw [hc,← add_assoc,← he']
  exact (last_letter hp.ok hx hb' hne).symm

end Mosaic

end PMix.Fixed
