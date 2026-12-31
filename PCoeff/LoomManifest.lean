module

public import PCoeff.LoomRecord

/-! # The finished intervals attached to a record -/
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


structure Manifest (B : Finset ℝ) (o : ℝ → ℝ) (R : Finset Span) : Prop where
  count : ∀ f : ℝ → ℝ → ℝ, (∑ P ∈ R, f P.lo P.hi) = ∑ b ∈ B, f (o b) b
  ends : ∀ P ∈ R, P.hi ∈ B ∧ o P.hi = P.lo

theorem Record.manifest (h : Record A B q ξ o) : ∃ R, Manifest B o R := by
  let g : {b // b ∈ B} → Span := fun b ↦ ⟨o b,b,h.smaller b b.property⟩
  refine ⟨B.attach.image g,?_,?_⟩
  · intro f
    rw [Finset.sum_image]
    · exact Finset.sum_attach B (fun b ↦ f (o b) b)
    intro a _ b _ hab
    exact Subtype.ext (congrArg Span.hi hab)
  intro P hP
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hP
  exact ⟨b.property,rfl⟩

end Loom

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
