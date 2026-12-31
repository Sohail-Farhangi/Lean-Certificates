module

public import PCoeff.BackMass
public import PCoeff.BackBound

/-! # Witnesses to the right of an induced return -/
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

theorem shelf_disjoint (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y)
    (hn : n ≤ (itinerary l i).length) (hN : N ≤ (itinerary l j).length)
    (hij : i ≠ j) (d : ℝ) (m M : ℕ) :
    Disjoint (shelf p q x y i d m n) (shelf p q x y j d M N) := by
  apply Set.disjoint_left.mpr
  intro a hi hj
  obtain ⟨o,ho,ht⟩ := mem_iUnion₂.mp hi
  obtain ⟨b,hb,hu⟩ := mem_iUnion₂.mp hj
  have hd := h.level_disjoint hp hw (i:=i) (j:=j) ((Finset.mem_Ico.mp ho).2.trans_le hn)
    ((Finset.mem_Ico.mp hb).2.trans_le hN) (fun h ↦ hij (congrArg Prod.fst h))
  exact Set.disjoint_left.mp hd (Set.image_mono inter_subset_left ht)
    (Set.image_mono inter_subset_left hu)

def Signal (p q : Rows (Fin k)) (x y : Fin k → ℝ) (i : Fin k) (d : ℝ) (m : ℕ) :=
  ∀ a ∈ strip q.top y i d, (p.iet x)^[m] a ∈ ends p x d

theorem Signal.inside (hs : Signal p q x y i d m)
    (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y) (N : ℕ) :
    shelf p q x y i d (m+1-N) (m+1) ⊆ sweep (p.iet x) (base x) (ends p x d) N := by
  intro b hb
  have ha := shelf_base h hp hw _ _ _ _ hb
  obtain ⟨j,hj,a,h₁,rfl⟩ := mem_iUnion₂.mp hb
  rw [Finset.mem_Ico] at hj
  refine mem_iUnion₂.mpr ⟨m-j,Finset.mem_range.mpr (by omega),?_,ha⟩
  rw [Set.mem_preimage,← Function.iterate_add_apply,Nat.sub_add_cancel (by omega : j ≤ m)]
  exact hs a h₁


end Back

end Tide
end RankBand
end PMix.Fixed
