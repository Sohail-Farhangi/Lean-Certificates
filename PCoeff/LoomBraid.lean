module

public import PCoeff.LoomGrowRecord
public import PCoeff.LoomAlign

/-! # The ordered construction aligns two extensions of a single family -/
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
variable {j o h : ℕ} {g v : Fin k → ℝ} {e : ℝ}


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


def Braided (O : Span) (J : ℝ) (P Q : Span) (A B : Finset ℝ) (q : ℝ → ℝ) :=
  Sync O J (insert P.lo A) (insert P.hi B) (insert Q.lo A) (insert Q.hi B)
    (expand false P A B q) (expand true Q A B q)

theorem Braided.align {O : Span} (hs : Braided O J P Q A B q)
    (h : Record A B q ξ o) (ha : Disjoint A B) (hc : Closed A B)
    (hR : Manifest B o R) (hp : Fresh P A B) (hq : Fresh Q A B) :
    Align O J (insert P R) (insert Q R) := by
  apply Sync.align hs (hp.record h false) (hq.record h true)
    (hp.apart ha) (hq.apart ha) (hp.closed hc) (hq.closed hc)
  · exact hR.extend (fun hx ↦ hp.hi (Finset.mem_union_right _ hx))
  exact hR.extend (fun hx ↦ hq.hi (Finset.mem_union_right _ hx))

end Loom

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
