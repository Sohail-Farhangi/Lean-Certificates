module

public import PCoeff.RowJump

/-! # Both ends of each top and bottom branch lie in the closed base -/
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

namespace RowArc


theorem bounds (hp : p.Valid) (hx : ∀ i, 0 < x i) (hr : p.bottom = p.top.reverse)
    (hL : L = ∑ i, x i) (i : Fin k) :
    0 ≤ position p.top x i ∧ position p.top x i + x i ≤ L ∧
    0 ≤ position p.bottom x i ∧ position p.bottom x i + x i ≤ L := by
  have h := Reflected.flip hp.1 (hp.2.2 i).1 x
  rw [← hr,spanLen_full hp.1 (fun j ↦ (hp.2.2 j).1)] at h
  have ht : 0 ≤ position p.top x i := (piece_subset_base hp.1
    (fun j ↦ (hp.2.2 j).1) hx i ⟨le_rfl,lt_add_of_pos_right _ (hx _)⟩).1
  have hb : 0 ≤ position p.bottom x i := (piece_subset_base hp.2.1
    (fun j ↦ (hp.2.2 j).2) hx i ⟨le_rfl,lt_add_of_pos_right _ (hx _)⟩).1
  exact ⟨ht,by linarith only [h,hL,hb],hb,by linarith only [h,hL,ht]⟩

end RowArc
end Loom

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
