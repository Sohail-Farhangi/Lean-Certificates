module

public import PCoeff.TroveFits

/-! # A future wide column avoids a different completed sweep -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed


namespace Traverse
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock Matrix
open scoped Matrix Classical
variable {k n m : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {i j o w : Fin k}
  {x y z f τ : Fin k → ℝ} {A B U : List (Fin k)}
  {a b c d s t u : ℝ} {G F : Set ℝ}

namespace Bank
open Prism Region
variable {D T K E R : ℝ} {h g : Fin k → ℝ}


namespace Trove
variable {F₀ : Fin k → ℝ}


theorem avoid (hp : p.Valid) (hw : Ends p w j) (ha : |p.jump x w| = tails D p x)
    (hl : Walk p l q) (hx : Widths l x y)
    (hn : w ≠ i) (hd : D < y i) : w ∉ itinerary l i := by
  induction hl generalizing x j with
  | nil => simpa [itinerary] using hn
  | @cons p r q a l h hl ih =>
    intro hv
    have hb := hd.trans_le (fits (.cons h hl) hx hv)
    obtain ⟨u,hu,hy⟩ := hx
    have hh : a.winner = w := by
      rcases h.ends.eq_or_swap hw with he|⟨h₁,h₂⟩
      · exact he.1
      have hj : w ≠ j := by rw [← h₁,← h₂]; exact h.1.symm
      have ht := thin_end hp hu.1 hw hj hb ha
      rw [← h₂] at hb
      rw [← h₁] at ht
      exact (ht.not_gt (hb.trans hu.2.1)).elim
    subst w
    have ho := thin_end hp hu.1 h.ends h.1 hb ha
    obtain ⟨m,hm,hm'⟩ := List.mem_flatMap.mp hv
    have hg := hd.trans_le (fits hl hy hm)
    rcases letter hm' with he|⟨he,_⟩
    · subst m
      obtain ⟨o,_,hj⟩ := h.carries
      exact ih (h.valid hp) hj (Trove.step h hp hu hg ha) hy hm
    rw [he,hu.2.2.2 _ h.1.symm] at hg
    exact ho.not_gt hg

end Trove
end Bank
end Traverse
end PMix.Fixed
