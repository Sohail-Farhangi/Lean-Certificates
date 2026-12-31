module

public import PCoeff.EntryOrder
public import PCoeff.StandardStar

/-! # Loop products positive in any prescribed entry -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Order
open PMix.Rauzy
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {l : List (Arrow (Fin k))} {x : Fin k → ℝ} {u : ℝ} {a b i : Fin k}
  {A B V W : List (Fin k)}

open Matrix Finset
open scoped Matrix
variable {j : Fin k} {v : List (Arrow (Fin k))}


def Link (p : Rows (Fin k)) (i j : Fin k) :=
  ∃ l, Walk p l p ∧ 0 < product ℝ l i j

theorem link_self (p : Rows (Fin k)) (i : Fin k) : Link p i i :=
  ⟨[],Walk.nil _,zero_lt_one.trans_le ((entry_grow [] i i).2 rfl)⟩

theorem Link.trans (h : Link p i b) (g : Link p b j) : Link p i j := by
  obtain ⟨l,hl,he⟩ := h
  obtain ⟨v,hv,hf⟩ := g
  exact ⟨l++v,hl.append hv,(mul_pos he hf).trans_le (entry_join _ _ _ _ _)⟩

theorem star_edge (hp : p.Valid) (hq : Reach p q) (h : Ends q i j) (hne : i ≠ j) :
    Link p i j := by
  obtain ⟨e,r,he,hw,hl⟩ := h.move (hq.valid hp) hne
  obtain ⟨l,hh⟩ := hq
  have g := hh.append (Walk.cons he (.nil _))
  obtain ⟨v,hv⟩ := g.reverse
  refine ⟨_,g.append hv,lt_of_lt_of_le ?_ (entry_left (l++[e]) v i j)⟩
  apply lt_of_lt_of_le _ (entry_right l [e] i j)
  rw [← hw,← hl]
  exact winning e

theorem all_link (hp : Suspend.Standard p) (i j : Fin k) : Link p i j := by
  obtain ⟨b,hb⟩ := star_exists hp
  apply Link.trans (b:=b)
  · by_cases h : i = b
    · subst i; exact link_self _ _
    obtain ⟨q,hq,he⟩ := hb i h
    exact star_edge hp.1 hq he h
  by_cases h : j = b
  · subst j; exact link_self _ _
  obtain ⟨q,hq,he⟩ := hb j h
  exact star_edge hp.1 hq he.swap (Ne.symm h)

end Order

end PMix.Fixed
