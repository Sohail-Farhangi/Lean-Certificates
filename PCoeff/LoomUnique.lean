module

public import PCoeff.LoomSplice

/-! # Uniqueness of the output of a list change -/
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


theorem split_unique {K W : List ℝ} (h : H ++ K = X ++ W)
    (hl : (H.length:ℝ) = X.length) : H = X ∧ K = W := by
  have he : H.length = X.length := by exact_mod_cast hl
  have h₁ := congrArg (List.take H.length) h
  have h₂ := congrArg (List.drop H.length) h
  simp only [List.take_left,List.drop_left] at h₁ h₂
  rw [he,List.take_left] at h₁
  rw [he,List.drop_left] at h₂
  exact ⟨h₁,h₂⟩

theorem Splice.put (h : Splice t y X Y) (h' : Splice t y X Z) : Y = Z := by
  obtain ⟨A,B,ht,rfl,rfl⟩ := h
  obtain ⟨C,D,hu,hv,rfl⟩ := h'
  obtain ⟨rfl,rfl⟩ := split_unique hv (ht.symm.trans hu)
  rfl

theorem Splice.pop (h : Splice t y X Z) (h' : Splice t b Y Z) : y = b ∧ X = Y := by
  obtain ⟨A,B,ht,rfl,rfl⟩ := h
  obtain ⟨C,D,hu,rfl,hv⟩ := h'
  obtain ⟨rfl,he⟩ := split_unique hv (ht.symm.trans hu)
  obtain ⟨rfl,rfl⟩ := List.cons.inj he
  exact ⟨rfl,rfl⟩

end Loom

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
