module

public import PCoeff.LoomRoom
public import PCoeff.LoomStream

/-! # All three possible changes across a gap -/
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


structure Updates (A B : Finset ℝ) (q : ℝ → ℝ) (ξ : ℝ → List ℝ) (o : ℝ → ℝ) : Prop where
  below : ∀ t ∈ B, Room A B t (ξ t) → o t < t
  wait : ∀ t u, t < u → Gap (A ∪ B) t u → t ∉ A → t ∉ B → ξ t = ξ u
  push : ∀ t u, t < u → Gap (A ∪ B) t u → Room A B t (ξ t) → t ∈ A →
    Splice (q t) t (ξ t) (ξ u)
  pop : ∀ t u, t < u → Gap (A ∪ B) t u → Room A B t (ξ t) → t ∈ B →
    Splice (q t) (o t) (ξ u) (ξ t)

theorem Legal.updates (h : Legal A B q) :
    ∃ ξ o, ((∀ t, (∀ x ∈ A ∪ B, t ≤ x) → ξ t = []) ∧ Updates A B q ξ o) := by
  choose f g hg using h.action
  obtain ⟨ξ,hξ,he⟩ := stream (A ∪ B) f
  refine ⟨ξ,fun t ↦ g t (ξ t),⟨hξ,?_,?_,?_,?_⟩⟩
  · intro t ht hr
    exact hr.2 _ (((hg t _ hr).2 ht).mem _ |>.mpr (Or.inl rfl))
  · intro t u htu h₀ ha hb
    exact ((he t u htu h₀).trans (ite_eq_right (by simp [ha,hb]))).symm
  · intro t u htu h₀ hr ha
    rw [he t u htu h₀,ite_eq_left (Finset.mem_union_left _ ha)]
    exact (hg t _ hr).1 ha
  intro t u htu h₀ hr hb
  rw [he t u htu h₀,ite_eq_left (Finset.mem_union_right _ hb)]
  exact (hg t _ hr).2 hb

end Loom

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
