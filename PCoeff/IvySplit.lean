module

public import PCoeff.TideDuel

/-! # An offset in a substituted itinerary -/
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


namespace Ivy
open Prism

open Harbor Traverse Traverse.Region
variable {M N : ℕ} {S : Set ℝ}


open Tide
variable {J L : List (Arrow (Fin k))} {Y : Fin k → ℝ}


theorem split {α : Type*} (v : List α) (g : α → List α)
    (hn : n < (v.flatMap g).length) :
    ∃ m, ∃ hm : m < v.length, ∃ j < (g v[m]).length,
      n = j + ((v.take m).flatMap g).length := by
  induction v generalizing n with
  | nil => simp at hn
  | cons a v ih =>
    rw [List.flatMap_cons,List.length_append] at hn
    by_cases h : n < (g a).length
    · exact ⟨0,by simp,n,h,by simp⟩
    obtain ⟨m,hm,j,hj,he⟩ := ih (n:=n-(g a).length) (by omega)
    refine ⟨m+1,by simpa using hm,j,by simpa using hj,?_⟩
    rw [List.take_succ_cons,List.flatMap_cons,List.length_append]
    omega

end Ivy
end RankBand
end PMix.Fixed
