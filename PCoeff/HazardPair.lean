module

public import PCoeff.HazardBranch
public import PCoeff.HazardImmediate

/-! # One-step savings for outer volume -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed


namespace Prism
namespace Hazard
open PMix.Rauzy Matrix Speed
open scoped Matrix Classical
variable {k N : ℕ} {x y z v : Fin k → ℝ} {p q r : Rows (Fin k)}
  {i j w : Fin k} {e f : Arrow (Fin k)} {l b : List (Arrow (Fin k))}
  {B D R a u δ ε : ℝ}


theorem tri {s t u : Side} (h : s ≠ t) (h' : u ≠ s) : u = t := by
  cases s <;> cases t <;> cases u <;> simp_all

theorem pair_le (hx : Tall x) (E : Set (Fin k → ℝ))
    (hb : 0 ≤ B) (hc : ∀ y ∈ E, ∃ e q, Step p e q ∧ y ∈ raw [e])
    (ht : ∀ {e q}, Step p e q → weight (gain e.winner e.loser x) (inward e E) ≤ B) :
    weight x E ≤ B := by
  have h (e : Arrow (Fin k)) (q : Rows (Fin k)) (he : Step p e q) :
      weight x (E ∩ raw [e]) ≤ odds e.winner e.loser x * B :=
    (branch_le he hx E).trans (mul_le_mul_of_nonneg_left (ht he) (hx.odds_pos _ _).le)
  by_cases hE : E.Nonempty
  · obtain ⟨y,hy⟩ := hE
    obtain ⟨e,q,he,_⟩ := hc y hy
    by_cases hm : ∃ f r, Step p f r ∧ e.side ≠ f.side
    · obtain ⟨f,r,hf,hn⟩ := hm
      have hs : E ⊆ (E ∩ raw [e]) ∪ (E ∩ raw [f]) := by
        intro z hz
        obtain ⟨g,s,hg,hz'⟩ := hc z hz
        by_cases ho : g.side = e.side
        · rw [(hg.unique he ho).1] at hz'
          exact Or.inl ⟨hz,hz'⟩
        have hv : g.side = f.side := tri hn ho
        rw [(hg.unique hf hv).1] at hz'
        exact Or.inr ⟨hz,hz'⟩
      refine (hx.weight_mono hs).trans ((weight_union hx _ _).trans
        ((add_le_add (h e q he) (h f r hf)).trans_eq ?_))
      obtain ⟨hw,hl⟩ := he.other hf hn
      rw [← hw,← hl,← add_mul,hx.odds_add,one_mul]
    have hs : E ⊆ E ∩ raw [e] := by
      intro z hz
      obtain ⟨g,s,hg,hz'⟩ := hc z hz
      have hv : e.side = g.side := Classical.byContradiction fun hn ↦ hm ⟨g,s,hg,hn⟩
      rw [(hg.unique he hv.symm).1] at hz'
      exact ⟨hz,hz'⟩
    refine (hx.weight_mono hs).trans ((h e q he).trans (mul_le_of_le_one_left hb ?_))
    linarith only [hx.odds_add e.winner e.loser,hx.odds_pos e.loser e.winner]
  rw [Set.not_nonempty_iff_eq_empty.mp hE,weight,inter_empty,measureReal_empty,mul_zero]
  exact hb

end Hazard
end Prism
end PMix.Fixed
