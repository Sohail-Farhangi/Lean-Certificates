module

public import PCoeff.ThreadOrigin
public import PCoeff.DeckBalls
public import PCoeff.ForwardPlane
public import PCoeff.ReversePlane
public import PCoeff.FutureWord
public import PCoeff.PastWord

/-! # The two geometric faces read by a packet ray -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Thread
open PMix.Tree PMix.Window Radial Radial.Plant LocalTest PMix.Rauzy PMix.Marker
open Return Suspend Tape Pressure Deck
variable {k : ℕ} {r : Rows (Fin k)} {A J : List (Arrow (Fin k))}
  (C : Cut r A J) (hs : Standard r) (hc : Clean (A++J)) {a : ℝ} (M : Margin r A J a)
  {Y : ℤ → Bundle (Gaps r A J)} {ι η : Type} {i : ℤ} {b : Bool}

def face (b : Bool) : Plane (gauge C M) k :=
  if b then reversePlane C M hs hc else forwardPlane C M

def point (Y : ℤ → Bundle (Gaps r A J)) (i : ℤ) (b : Bool) : Space k :=
  if b then pastAt C hs (unroll Y) (seam Y i) else future C (unroll Y) (seam Y i)

theorem point_tile (Y : ℤ → Bundle (Gaps r A J)) (i : ℤ) (b : Bool) (m : ℕ) :
    point C hs Y i b ∈ (face C hs hc M b).tile
      (part (unroll Y) (beginAt b (seam Y i) m) m) := by
  cases b
  · exact future_tile C _ _ _
  · exact past_tile C hs _ _ _

variable [Fintype ι] [Fintype η] {K ρ : ℝ} {n : ℕ}
  (D : Pack (gauge C M) K ρ n ι η) {ω : ℕ → ι ⊕ η}

theorem point_read (h : Along Y D.item i b ω) (m : ℕ) :
    point C hs Y i b ∈ (face C hs hc M b).tile
      (D.join (readWord b (word ω m))) := by
  have he := unroll_patch Y (beginAt b i m) m
  rw [start] at he
  have hu := D.rewrite_tile (face C hs hc M b) (he.trans (h.patch_read m))
  rw [← hu]
  exact point_tile C hs hc M Y i b _

end Thread

end PMix.Fixed
