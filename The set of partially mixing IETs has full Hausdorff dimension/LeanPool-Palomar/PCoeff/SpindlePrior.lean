module

public import PCoeff.SpindleShift
public import PCoeff.SpindleEqual

/-! # Reading an earlier floor in the string -/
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


namespace Spindle
open Prism

open Harbor Tide Traverse Traverse.Region
variable {M N : ℕ} {S : Set ℝ}


variable {g : ℝ} {A₀ B₀ F : Set ℝ} {m₁ m₂ : ℕ}


theorem divide (hL : 0 < M) (hr : 0 < m) (hm : m ≤ n*M) :
    ∃ o : ℕ, 0 < o ∧ o ≤ n ∧ m ≤ o*M ∧ o*M-m < M := by
  let t := (m-1)/M
  have ht : t < n := (Nat.div_lt_iff_lt_mul hL).mpr (by omega)
  have h₁ : t*M ≤ m-1 := Nat.div_mul_le_self _ _
  have h₂ : m-1 < (t+1)*M := (Nat.div_lt_iff_lt_mul hL).mp (Nat.lt_succ_self t)
  exact ⟨t+1,Nat.succ_pos _,ht,by omega,by rw [Nat.succ_mul]; omega⟩

theorem StringAt.prior (hs : StringAt q y i g u n)
    (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y)
    (hr : 0 < m) (hm : m ≤ n*(itinerary l i).length) :
    ∃ o : ℕ, 0 < o ∧ o ≤ n ∧
      ∃ t < (itinerary l i).length, (p.iet x)^[m] ((p.iet x)^[t] (u+o*g)) = u := by
  obtain ⟨o,ho,hon,h₁,h₂⟩ := divide (itinerary_pos _ _) hr hm
  have ht : StringAt q y i g u o := ⟨hs.drift,fun a h₀ ha ↦ hs.fit a h₀ (ha.trans hon)⟩
  refine ⟨o,ho,hon,_,h₂,?_⟩
  rw [← Function.iterate_add_apply,Nat.add_sub_of_le h₁,ht.shift h hp hw le_rfl]
  simp

end Spindle
end RankBand
end PMix.Fixed
