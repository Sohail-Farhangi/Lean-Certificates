module

public import PCoeff.RowMiss
public import PCoeff.RowBraid
public import PCoeff.RowLegal

/-! # Realizing the orbit schedule as a family of intervals -/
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


theorem SplitPair.fit (hx : ∀ i, 0 < x i) (hr : p.bottom = p.top.reverse)
    (hL : L = ∑ i, x i) (hf : ∀ i, ∀ j < m, (p.iet x)^[j] P.hi ≠ hub p x i)
    (he : ∀ j < m, (p.iet x)^[j] P.hi ≠ L/2) :
    ∃ R, Fit p x hx P Q m n L c R := by
  have hd : Design p x hx P Q m n L c A B (seats (p.iet x) P Q m n) :=
    ⟨h.legal hl hL,h.closed,h.initial,h.final,fun _ ha ↦ (h.start_bounds ha).1,
      fun _ hb ↦ (h.stop_bounds hb).2,fun _ ht ↦ h.low_count ht,fun _ ht ↦ h.high_count ht,
      fun i ↦ h.avoids (hub_inside hl.valid.1 hx hL i) (hf i),h.misses he,
      h.braided hl hx hr hL⟩
  exact hd.realize

end RowArc
end Loom

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
