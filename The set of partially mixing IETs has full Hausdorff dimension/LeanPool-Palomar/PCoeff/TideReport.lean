module

public import PCoeff.TideTick
public import PCoeff.TideMove
public import PCoeff.StrandMove

/-! # Every top label admits a distinguished encounter with the original boundary -/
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


theorem report (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y)
    (hz : product ℝ l *ᵥ z ∈ cone p)
    (ht : ∀ i, height p (product ℝ l *ᵥ z) i ≤ K) (d : ℝ) :
    Report p q l x y z K d := by
  induction l using List.reverseRecOn generalizing q z y with
  | nil =>
    cases h
    have he : x = y := by simpa [product] using hw.2
    subst y
    simp only [product,List.map_nil,List.prod_nil,Matrix.one_mulVec] at hz ht
    intro i
    refine ⟨0,itinerary_pos _ _,fun _ ha ↦ mem_iUnion.mpr ⟨i,ha⟩,?_⟩
    simpa only [Nat.cast_zero,zero_add,one_mul] using
      (le_add_of_nonneg_right (hz.2 i) : Suspend.up p z i ≤ height p z i).trans (ht i)
  | append_singleton l e ih =>
    obtain ⟨r,hr,he⟩ := Suspend.snoc h
    have h₁ := hr.valid hp
    have hl := Strand.front hr he hw
    have h₂ := he.width_iff.mpr ⟨(h.width_iff.mp hw).1,rfl⟩
    rw [product_append,← Matrix.mulVec_mulVec,
      show product ℝ [e] = e.matrix ℝ by simp [product]] at hz ht
    intro i
    obtain ⟨m,hm,ha,hb⟩ := ih hr hl hz ht i
    rw [ticks]
    have hu := (flag_step (signed he h₁ z) i).1
    by_cases hi : e.side = Side.bottom ∧ i = e.loser
    · rw [ite_eq_left hi.2]
      refine ⟨m+(itinerary l e.winner).length,by omega,?_,?_⟩
      · intro a ha'
        rw [Function.iterate_add_apply]
        obtain ⟨hs,rfl⟩ := hi
        obtain ⟨h₃,h₄⟩ := move he h₁ h₂ hs ha'
        rw [ending (read_letter hr hp hl h₃)]
        exact ha _ h₄
      rw [hu,ite_eq_left hi,Nat.cast_add]
      linarith only [hb,scale_height hr hp ht e.winner]
    refine ⟨m,by omega,fun a ha' ↦ ha a (keep he h₁ h₂ hi d ha'),?_⟩
    rwa [hu,ite_eq_right hi,add_zero]

end Tide
end RankBand
end PMix.Fixed
