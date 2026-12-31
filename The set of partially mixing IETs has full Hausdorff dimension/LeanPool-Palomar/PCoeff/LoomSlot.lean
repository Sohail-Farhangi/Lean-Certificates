module

public import PCoeff.LoomSplice

/-! # Feasibility of changes at integral slots -/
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


def Slot (t : ℝ) := ∃ i : ℕ, t = i

theorem slot (h : Whole t) (ht : 0 ≤ t) : Slot t := by
  obtain ⟨i,rfl⟩ := h
  have hi : 0 ≤ i := by exact_mod_cast ht
  exact ⟨i.toNat,by exact_mod_cast (Int.toNat_of_nonneg hi).symm⟩

theorem can_put (hs : Slot t) (hl : t ≤ X.length) (a : ℝ) :
    ∃ Y, Splice t a X Y := by
  obtain ⟨i,rfl⟩ := hs
  have he : i ≤ X.length := by exact_mod_cast hl
  exact ⟨X.take i ++ a :: X.drop i,X.take i,X.drop i,
    by rw [List.length_take,min_eq_left he],(List.take_append_drop i X).symm,rfl⟩

theorem can_pop (hs : Slot t) (hl : t < X.length) :
    ∃ Y a, Splice t a Y X := by
  obtain ⟨i,rfl⟩ := hs
  have he : i < X.length := by exact_mod_cast hl
  have hx : ∃ a Z, X.drop i = a::Z := by
    cases h : X.drop i with
    | nil =>
      have h' := congrArg List.length h
      rw [List.length_drop,List.length_nil] at h'
      omega
    | cons a Z => exact ⟨a,Z,rfl⟩
  obtain ⟨a,Z,hz⟩ := hx
  exact ⟨X.take i ++ Z,a,X.take i,Z,by rw [List.length_take,min_eq_left he.le],
    rfl,by rw [← hz,List.take_append_drop]⟩

end Loom

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
