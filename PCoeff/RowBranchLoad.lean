module

public import PCoeff.RowJump
public import PCoeff.RowFresh

/-! # Agreement of departure and arrival list lengths inside a branch -/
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


namespace Relay
variable {j o : ℕ} {g v : Fin k → ℝ} {e : ℝ}


namespace Loft
variable {α β : ℝ} {M N : ℕ}

open Prism.Hinge.Strand Matrix
variable {P W : List (Fin k)}

namespace PrismPair
variable {L J : ℝ}

open scoped Classical
variable {P Q : Span} {D E R : Finset Span}

namespace Loom
variable {A B C F G : Finset ℝ} {q q' o o' : ℝ → ℝ} {ξ η : ℝ → List ℝ}
  {X Y Z H : List ℝ}

namespace RowArc

variable (h : SplitPair (p.iet x) P Q m n L c A B) (hl : Link p x P Q m n)
include h hl


theorem SplitPair.branch_load (ht : t ∈ Ioc 0 L)
    (hu : t+p.jump x i ∈ Ioc 0 L)
    (hb : t ∈ Icc (position p.top x i) (position p.top x i+x i)) :
    load (insert P.lo A) (insert P.hi B) t =
      load (insert Q.lo A) (insert Q.hi B) (t+p.jump x i) := by
  obtain ⟨f,g,h₁,h₂,he⟩ := hl.arcs
  have hh := closed_jump hl.valid.1 hl.pos h₁ hb
  have hv := closed_jump hl.valid.1 hl.pos h₂ hb
  rw [he] at hv
  rw [h.initial.mass,h.at_cut ht,h.final.mass,h.at_cut hu]
  rw [arrivals h.high.last,coreRank] at hh
  rw [arrivals h.low.last,coreRank] at hv
  simp only [stock,shade,delta,band,sub_sub_cancel]
  linarith only [hh,hv]

end RowArc
end Loom

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
