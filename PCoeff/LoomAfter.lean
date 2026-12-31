module

public import PCoeff.LoomCut

/-! # The list immediately to the right of a branch endpoint -/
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


theorem Record.after (h : Record A B q ξ o)
    (ht : t < u) (hg : Gap (A ∪ B) t u) :
    ∀ x ∈ ξ u, x ≤ t := by
  intro x hx
  by_cases ha : t ∈ A
  · rcases ((h.push t u ht hg ha).mem x).mp hx with rfl|hx
    · exact le_rfl
    exact (h.early t x hx).le
  by_cases hb : t ∈ B
  · exact (h.early t x (((h.pop t u ht hg hb).mem x).mpr (Or.inr hx))).le
  rw [← h.wait t u ht hg ha hb] at hx
  exact (h.early t x hx).le

theorem repeated (g : ℝ → ℝ) (h : ∀ x ∈ X, g x = a) :
    X.map g = List.replicate X.length a := by
  induction X with
  | nil => simp
  | cons x X ih =>
    rw [List.map_cons,h x List.mem_cons_self,ih (fun y hy ↦ h y (List.mem_cons_of_mem _ hy)),
      List.length_cons,List.replicate_succ]

end Loom

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
