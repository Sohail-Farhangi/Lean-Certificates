module

public import PCoeff.LoomExit
public import PCoeff.LoomEarly

/-! # Growing a record by one interval at an extreme slot -/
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

variable {w : Bool}


theorem Fresh.record (h : Fresh P A B) (hr : Record A B q ξ o) (w : Bool) :
    Record (insert P.lo A) (insert P.hi B) (expand w P A B q)
      (grow w P ξ) (stretch P o) := by
  refine ⟨h.size hr w,grow_early hr w P,stretch_lt hr P,
    fun _ _ hu hg ha hb ↦ wait_more hr hu hg ha hb w,?_,?_⟩
  · intro t u hu hg ht
    rcases Finset.mem_insert.mp ht with rfl|ht
    · exact h.enter hr hu hg w
    obtain ⟨hl,hh⟩ := h.out (Finset.mem_union_left _ ht)
    rw [expand,ite_eq_right (not_or.mpr ⟨hl,hh⟩),grow,grow,gap_tip hg hu hl hh]
    exact local_splice (hr.push t u hu (narrow hg) ht) w P t
  intro t u hu hg ht
  rcases Finset.mem_insert.mp ht with rfl|ht
  · exact h.exit hr hu hg w
  obtain ⟨hl,hh⟩ := h.out (Finset.mem_union_right _ ht)
  rw [expand,ite_eq_right (not_or.mpr ⟨hl,hh⟩),stretch,ite_eq_right hh,grow,grow,
    gap_tip hg hu hl hh]
  exact local_splice (hr.pop t u hu (narrow hg) ht) w P t

end Loom

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
