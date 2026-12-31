module

public import PCoeff.OarObstruction

/-! # Opening or closing a specified slot in an ordered list -/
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


def Splice (t x : ℝ) (X Y : List ℝ) :=
  ∃ H K : List ℝ, t = H.length ∧ X = H++K ∧ Y = H++x::K

theorem Splice.size (h : Splice t y X Y) : Y.length = X.length + 1 := by
  obtain ⟨H,K,_,rfl,rfl⟩ := h
  simp [Nat.add_assoc]

theorem Splice.map (h : Splice t y X Y) (f : ℝ → ℝ) :
    Splice t (f y) (X.map f) (Y.map f) := by
  obtain ⟨H,K,rfl,rfl,rfl⟩ := h
  exact ⟨H.map f,K.map f,by simp,by simp,by simp⟩

theorem Splice.prepend (h : Splice t y X Y) (a : ℝ) :
    Splice (t+1) y (a::X) (a::Y) := by
  obtain ⟨H,K,rfl,rfl,rfl⟩ := h
  exact ⟨a::H,K,by simp,rfl,rfl⟩

theorem Splice.extend (h : Splice t y X Y) (a : ℝ) :
    Splice t y (X++[a]) (Y++[a]) := by
  obtain ⟨H,K,rfl,rfl,rfl⟩ := h
  exact ⟨H,K++[a],rfl,by simp,by simp⟩

end Loom

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
