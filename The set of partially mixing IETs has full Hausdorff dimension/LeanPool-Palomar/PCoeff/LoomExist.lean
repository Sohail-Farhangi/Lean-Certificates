module

public import PCoeff.LoomUpdate
public import PCoeff.LoomStart

/-! # Existence of an ordered process for every legal choice of slots -/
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


theorem Legal.record (h : Legal A B q) : ∃ ξ o, Record A B q ξ o := by
  obtain ⟨ξ,o,h₀,g⟩ := h.updates
  have hr (u : ℝ) : Room A B u (ξ u) := by
    obtain ⟨t,ht,he⟩ := first (A ∪ B) u
    apply walk (A ∪ B) (fun t ↦ Room A B t (ξ t)) ht
    · rw [h₀ t he]
      exact room_empty he
    intro a b _ hab _ hg ha
    exact room_step h ha hab hg (g.push a b hab hg ha) (g.pop a b hab hg ha) (g.wait a b hab hg)
  exact ⟨ξ,o,fun t ↦ (hr t).1,fun t ↦ (hr t).2,fun t ht ↦ g.below t ht (hr t),g.wait,
    fun t u ht hg ↦ g.push t u ht hg (hr t),fun t u ht hg ↦ g.pop t u ht hg (hr t)⟩

end Loom

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
