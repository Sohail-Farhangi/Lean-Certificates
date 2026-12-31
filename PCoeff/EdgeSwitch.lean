module

public import PCoeff.EdgeBalance
public import PCoeff.EdgeBottom

/-! # The removed right-endpoint event is a translate of the moved one -/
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

variable {u w : List (Fin k)} {v : Fin k → ℝ}


def stepShift (p : Rows (Fin k)) (e : Arrow (Fin k)) (x : Fin k → ℝ) :=
  position (p.losing e.side) x e.winner - position (p.winning e.side) x e.winner

variable {s : ℝ}

theorem moved_iff (h : Cuts p q e x y) (hw : WidthStep e x y) (he : e.winner ≠ e.loser) :
    t ∈ off e x y ↔ t + stepShift p e x ∈ moved q e y := by
  rw [moved,piece,h.moved,off,← h.win_tail,hw.2.2.2 _ he.symm,stepShift,
    Set.mem_Ico,Set.mem_Ico]
  constructor <;> intro h' <;> constructor <;> linarith only [h'.1,h'.2]

theorem insides (h : Cuts p q e x y) (hw : WidthStep e x y) (ht : t ∈ off e x y)
    (hs : |s| ≤ y e.winner) :
    first s t ∈ piece (p.winning e.side) x e.winner ∧
      last s t ∈ piece (p.winning e.side) x e.winner := by
  have hc (u : ℝ) (hu : u ≤ y e.winner) (hu' : 0 ≤ u) :
      t-u ∈ piece (p.winning e.side) x e.winner := by
    rw [piece,Set.mem_Ico]
    rw [off,Set.mem_Ico] at ht
    constructor <;> linarith only [h.win_tail,hw.2.2.1,hu,hu',ht.1,ht.2]
  have hn := (abs_nonneg s).trans hs
  exact ⟨hc _ (max_le ((le_abs_self s).trans hs) hn) (le_max_right _ _),
    hc _ (max_le ((neg_le_abs s).trans hs) hn) (le_max_right _ _)⟩

theorem switched (hp : p.Valid) (h : Cuts p q e x y) (hw : WidthStep e x y)
    (ht : t ∈ off e x y) (hs : |s| ≤ y e.winner) :
    t ∈ good p x v s ↔ t + stepShift p e x ∈ good p x v s := by
  obtain ⟨ha,hb⟩ := insides h hw ht hs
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
