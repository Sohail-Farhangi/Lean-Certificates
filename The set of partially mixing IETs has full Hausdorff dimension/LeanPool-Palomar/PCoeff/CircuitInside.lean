module

public import PCoeff.CircuitBack
public import PCoeff.CircuitBand

/-! # Cyclic slices of the full column lie in the boundary sweep -/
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


namespace Circuit
open Prism Tide Harbor Traverse Traverse.Region
variable {M N : ℕ} {S : Set ℝ}


def ringSet (p q : Rows (Fin k)) (l : List (Arrow (Fin k))) (x y : Fin k → ℝ)
    (i : Fin k) (d : ℝ) (m N : ℕ) :=
  ⋃ j ∈ Finset.range N,
    (p.iet x)^[back (itinerary l i).length m j] '' overlap q y i d

theorem inside (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y)
    (_hi : m < (itinerary l i).length) (ha : Signal p q x y i d m)
    (hn : N ≤ (itinerary l i).length) :
    ringSet p q l x y i d m N ⊆ sweep (p.iet x) (base x) (near p x d) N := by
  intro b hb
  obtain ⟨j,hj,a,hs,rfl⟩ := mem_iUnion₂.mp hb
  have hj' := (Finset.mem_range.mp hj).trans_le hn
  obtain ⟨h₁,h₂⟩ := both hs
  refine mem_iUnion₂.mpr ⟨j,hj,?_,h.level_base hp hw i _ (mem_image_of_mem _ h₁.1)⟩
  rw [Set.mem_preimage,← Function.iterate_add_apply]
  by_cases h₃ : j ≤ m
  · rw [back,ite_eq_left h₃,Nat.add_sub_of_le h₃]
    exact ha a h₁
  rw [back,ite_eq_right h₃,Nat.add_sub_of_le (by omega : j ≤ (itinerary l i).length+m),
    add_comm,Function.iterate_add_apply,ending (read_letter h hp hw h₁.1)]
  rw [(h.valid hp).iet_apply (h.width_iff.mp hw).1 h₁.1]
  exact ha _ h₂

end Circuit
end RankBand
end PMix.Fixed
