module

public import PCoeff.BackJoin
public import PCoeff.BackOutside

/-! # Right contact on a genuine floor at arbitrary depth -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed



namespace RankBand
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
open scoped Matrix
variable {k n m l : ℕ} {p : Rows (Fin k)} {x z f : Fin k → ℝ} {i j : Fin k}
  {a b c d r s t u v y : ℝ} {T : ℝ → ℝ} {U V : List (Fin k)}

open Prism.Hinge Prism.Hinge.Strand
variable {G : Set ℝ} {A : List (Fin k)}

variable {q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {y X v τ : Fin k → ℝ} {K : ℝ}


namespace Tide
open Prism

open Harbor Traverse Traverse.Region
variable {M N : ℕ} {S : Set ℝ}

namespace Back

theorem report (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y)
    (hz : product ℝ l *ᵥ z ∈ interior (cone p))
    (ht : ∀ i, height p (product ℝ l *ᵥ z) i ≤ K) (d : ℝ) :
    Report p q l x y z K d := by
  induction l using List.reverseRecOn generalizing q z y with
  | nil =>
    cases h
    have he : x = y := by simpa [product] using hw.2
    subst y
    simp only [product,List.map_nil,List.prod_nil,Matrix.one_mulVec] at ht
    intro i _ hu
    refine ⟨0,itinerary_pos _ _,fun _ ha ↦ mem_iUnion.mpr ⟨i,ha⟩,?_⟩
    simpa only [Nat.cast_zero,zero_add,one_mul] using
      hu.trans (ht i)
  | append_singleton l e ih =>
    obtain ⟨r,hr,he⟩ := Suspend.snoc h
    have h₁ := hr.valid hp
    have hl := Strand.front hr he hw
    have h₂ := he.width_iff.mpr ⟨(h.width_iff.mp hw).1,rfl⟩
    rw [product_append,← Matrix.mulVec_mulVec,
      show product ℝ [e] = e.matrix ℝ by simp [product]] at hz ht
    have hv := ih hr hl hz ht
    intro i h₀ hu
    by_cases hw' : i = e.winner
    · subst i
      exact (outside he h₁ (interior_walk hr hp hz) ⟨h₀,hu⟩).elim
    by_cases hi : i = e.loser
    · subst i
      obtain ⟨ha,hb,hc⟩ := losing he h₁ z
      rw [hc] at hu
      refine join hr hp hl hv ht h₀ hu ha hb (fun a ↦ both he h₁ h₂) ?_
      cases hs : e.side <;> simp [ticks,add_comm]
    obtain ⟨ha,hb,hc⟩ := still he h₁ h₂ hw' hi z d
    rw [hb,hc] at hu
    obtain ⟨m,hm,hs,ht'⟩ := hv i (h₀.trans_eq hb) hu
    refine ⟨m,by simpa only [ticks,ite_eq_right hi,add_zero] using hm,?_,hb.trans_le ht'⟩
    intro a haa
    exact hs a (ha ▸ haa)

end Back

end Tide
end RankBand
end PMix.Fixed
