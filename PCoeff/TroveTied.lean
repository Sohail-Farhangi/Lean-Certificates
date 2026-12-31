module

public import PCoeff.TroveStep

/-! # No intervening change of winner while the same label remains broad -/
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


theorem tied (hp : p.Valid) (hw : Ends p w j) (ha : |p.jump x w| = tails D p x)
    (hl : Walk p l q) (hx : Widths l x y) (hd : D < y w) :
    ∀ e ∈ l, e.winner = w := by
  induction hl generalizing x j with
  | nil => simp
  | @cons p r q a l h hl ih =>
    obtain ⟨u,hu,hy⟩ := hx
    have hb := hd.trans_le (width_mono hy w)
    have hc := hb.trans_le (width_mono (l:=[a]) (x:=x) (y:=u)
      ⟨u,hu,(h.width_iff.mp hu).1,rfl⟩ w)
    have hh : a.winner = w := by
      rcases h.ends.eq_or_swap hw with he|⟨h₁,h₂⟩
      · exact he.1
      obtain ⟨e,q',h',hw',hl'⟩ := hw.move hp (by rw [← h₁,← h₂]; exact h.1.symm)
      obtain ⟨U,_,hf,_⟩ := faces h'
      rw [hw',hl'] at hf
      rw [hf.distance hp hu.1,hf.tails_eq hc] at ha
      have ht := (thin_last.mp ((tail_below hu.1 _ _).2.mp ha)).2
      rw [← h₂] at hc
      rw [← h₁] at ht
      exact (ht.not_gt (hc.trans hu.2.1)).elim
    subst w
    obtain ⟨j,_,hj⟩ := h.carries
    intro e he
    rcases List.mem_cons.mp he with rfl|he
    · rfl
    exact ih (h.valid hp) hj (Trove.step h hp hu hb ha) hy e he

end Trove
end Bank
end Traverse
end PMix.Fixed
