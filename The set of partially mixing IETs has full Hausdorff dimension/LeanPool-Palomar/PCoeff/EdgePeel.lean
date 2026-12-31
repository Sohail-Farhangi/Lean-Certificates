module

public import PCoeff.EdgeRead

/-! # Peeling the first return from an arbitrary labelled path -/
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


theorem follow_prefix (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (h : follows p x u a b) (g : follows p x w a t) (hlen : u.length ≤ w.length) :
    ∃ W, w = u++W ∧ follows p x W b t := by
  induction u generalizing w a with
  | nil =>
    change a = b at h
    subst b
    exact ⟨w,rfl,g⟩
  | cons i u ih =>
    cases w with
    | nil => simp at hlen
    | cons j w =>
      rw [follows] at h g
      have hi := piece_unique hx h.1 g.1 (hp.2.2 i).1 (hp.2.2 j).1
      subst j
      obtain ⟨W,rfl,hW⟩ := ih h.2 g.2 (by simpa using hlen)
      exact ⟨W,rfl,hW⟩

theorem peel (h : Walk p l q) (hp : p.Valid) (hx : Widths l x y) (ha : a ∈ base y)
    (hb : b ∈ base y) (hf : follows p x w a b) (hw : w ≠ []) :
    ∃ i W, a ∈ piece q.top y i ∧ w = itinerary l i ++ W ∧
      follows p x W (q.iet y a) b := by
  obtain ⟨i,hi⟩ := (h.valid hp).top_cover ha
  have ht := (h.tower hp hx hi).1
  have he : (itinerary l i).length ≤ w.length := by
    by_contra! hn
    exact ht.2.2.2.2 _ (List.length_pos_iff.mpr hw) hn ((ending hf).symm ▸ hb)
  obtain ⟨W,hW,h'⟩ := follow_prefix hp hx.positive (read_letter h hp hx hi) hf he
  exact ⟨i,W,hi,hW,h'⟩

end Edge

end PMix.Fixed
