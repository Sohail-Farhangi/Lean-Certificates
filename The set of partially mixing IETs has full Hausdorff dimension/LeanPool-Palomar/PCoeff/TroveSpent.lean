module

public import PCoeff.TroveTied

/-! # Terminal position persists until the end of a sweep -/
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


theorem stay (hp : p.Valid) (hw : Ends p w j) (ha : |p.jump x w| = tails D p x)
    (hl : Walk p l q) (hx : Widths l x y) (hd : D < y w) :
    (∃ j, Ends q w j) ∧ |q.jump y w| = tails D q y := by
  induction hl generalizing x j with
  | nil =>
    obtain rfl := hx.2
    exact ⟨⟨j,hw⟩,ha⟩
  | @cons p r q a l h hl ih =>
    have hh := tied hp hw ha (.cons h hl) hx hd a List.mem_cons_self
    subst w
    obtain ⟨u,hu,hy⟩ := hx
    obtain ⟨j,_,hj⟩ := h.carries
    exact ih (h.valid hp) hj (Trove.step h hp hu (hd.trans_le (width_mono hy _)) ha) hy

theorem thin_end (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (hw : Ends p w j) (hj : w ≠ j)
    (hd : D < x w) (ha : |p.jump x w| = tails D p x) : x j ≤ D := by
  obtain ⟨e,q,h,he,hj⟩ := hw.move hp hj
  obtain ⟨U,_,hf,_⟩ := faces h
  rw [he,hj] at hf
  rw [hf.distance hp hx,hf.tails_eq hd] at ha
  exact (thin_last.mp ((tail_below hx _ _).2.mp ha)).2

theorem spent (hp : p.Valid) (hw : Ends p w j) (ha : |p.jump x w| = tails D p x)
    (hl : Walk p l q) (hx : Widths l x y)
    (hi : Ends q i o) (hn : w ≠ i) (hd : D < y i) : y w ≤ D := by
  by_contra! hh
  obtain ⟨⟨m,hm⟩,h'⟩ := stay hp hw ha hl hx hh
  rcases hm.eq_or_swap hi with h|⟨_,he⟩
  · exact hn h.1
  subst m
  exact hd.not_ge (thin_end (hl.valid hp) (hl.width_iff.mp hx).1 hm hn hh h')

end Trove
end Bank
end Traverse
end PMix.Fixed
