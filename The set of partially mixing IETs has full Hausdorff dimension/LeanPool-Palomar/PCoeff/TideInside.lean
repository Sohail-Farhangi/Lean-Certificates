module

public import PCoeff.TideSignal

/-! # Floors just below a distinguished level lie in the boundary sweep -/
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


theorem Signal.inside (hs : Signal p q x y i d m)
    (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y) (N : ℕ) :
    shelf p q x y i d (m+1-N) (m+1) ⊆ sweep (p.iet x) (base x) (near p x d) N := by
  intro b hb
  have ha := shelf_base h hp hw _ _ _ _ hb
  obtain ⟨j,hj,a,h₁,rfl⟩ := mem_iUnion₂.mp hb
  rw [Finset.mem_Ico] at hj
  refine mem_iUnion₂.mpr ⟨m-j,Finset.mem_range.mpr (by omega),?_,ha⟩
  rw [Set.mem_preimage,← Function.iterate_add_apply,Nat.sub_add_cancel (by omega : j ≤ m)]
  exact hs a h₁

def Report (p q : Rows (Fin k)) (l : List (Arrow (Fin k))) (x y z : Fin k → ℝ)
    (K d : ℝ) :=
  ∀ i, ∃ m < (itinerary l i).length,
    Signal p q x y i d m ∧ Suspend.up q z i ≤ ((m:ℝ)+1)*K

end Tide
end RankBand
end PMix.Fixed
