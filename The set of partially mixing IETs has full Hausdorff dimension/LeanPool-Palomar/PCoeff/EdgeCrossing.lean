module

public import PCoeff.EdgeTransfer

/-! # Overlap comparison away from the crossing strip -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Edge
open PMix.Rauzy Suspend PMix.Fixed.Clock Matrix Finset
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {x y z τ : Fin k → ℝ} {a b t : ℝ} {i j : Fin k} {G : Set ℝ}



variable {s c d : ℝ} {v : Fin k → ℝ}

theorem inside_after (h : Cuts p q e x y) (hw : WidthStep e x y) (ht : t ∈ off e x y)
    (hs : position (p.winning e.side) x e.winner + |s| ≤ t) :
    first s t ∈ piece (p.winning e.side) x e.winner ∧
      last s t ∈ piece (p.winning e.side) x e.winner := by
  have hc (u : ℝ) (hu : u ≤ |s|) (hu' : 0 ≤ u) :
      t-u ∈ piece (p.winning e.side) x e.winner := by
    rw [piece,Set.mem_Ico]
    rw [off,Set.mem_Ico] at ht
    constructor <;> linarith only [h.win_tail,hw.2.2.1,hu,hu',hs,ht.1,ht.2]
  have hn := abs_nonneg s
  exact ⟨hc _ (max_le ((le_abs_self s)) hn) (le_max_right _ _),
    hc _ (max_le ((neg_le_abs s)) hn) (le_max_right _ _)⟩

theorem switched_after (hp : p.Valid) (h : Cuts p q e x y) (hw : WidthStep e x y)
    (ht : t ∈ off e x y) (hs : position (p.winning e.side) x e.winner + |s| ≤ t) :
    t ∈ good p x v s ↔ t + stepShift p e x ∈ good p x v s := by
  obtain ⟨ha,hb⟩ := inside_after h hw ht hs
  unfold stepShift
  cases he : e.side with
  | top =>
    rw [he] at ha hb
    exact good_top hp hw.1 ha hb rfl
  | bottom =>
    rw [he] at ha hb
    exact good_bottom hp hw.1 ha hb (neg_sub _ _).symm

end Edge
end PMix.Fixed
