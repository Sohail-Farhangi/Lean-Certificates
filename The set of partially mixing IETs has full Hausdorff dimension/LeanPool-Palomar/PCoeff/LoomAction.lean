module

public import PCoeff.LoomRecord

/-! # A total transition at a legal slot -/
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


def Room (A B : Finset ℝ) (t : ℝ) (X : List ℝ) :=
  (X.length:ℝ) = load A B t ∧ ∀ a ∈ X, a < t

theorem Legal.action (h : Legal A B q) (t : ℝ) (X : List ℝ) :
    ∃ (Y : List ℝ) (y : ℝ), Room A B t X →
      (t ∈ A → Splice (q t) t X Y) ∧
      (t ∈ B → Splice (q t) y Y X) := by
  by_cases hr : Room A B t X
  · by_cases ha : t ∈ A
    · obtain ⟨hs,hl⟩ := h.start t ha
      obtain ⟨Y,hy⟩ := can_put hs (hl.trans_eq hr.1.symm) t
      exact ⟨Y,0,fun _ ↦ ⟨fun _ ↦ hy,fun hb ↦ (Finset.disjoint_left.mp h.apart ha hb).elim⟩⟩
    by_cases hb : t ∈ B
    · obtain ⟨hs,hl⟩ := h.stop t hb
      obtain ⟨Y,y,hy⟩ := can_pop hs (hl.trans_eq hr.1.symm)
      exact ⟨Y,y,fun _ ↦ ⟨fun ht ↦ (ha ht).elim,fun _ ↦ hy⟩⟩
    exact ⟨[],0,fun _ ↦ ⟨fun ht ↦ (ha ht).elim,fun ht ↦ (hb ht).elim⟩⟩
  exact ⟨[],0,fun h ↦ (hr h).elim⟩

end Loom

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
