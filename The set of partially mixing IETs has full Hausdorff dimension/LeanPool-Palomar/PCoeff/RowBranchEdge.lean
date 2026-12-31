module

public import PCoeff.RowWalls

/-! # Inclusion of the two open and half-open branches -/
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


theorem open_branch (hp : p.Valid) (hx : ∀ i, 0 < x i) (hr : p.bottom = p.top.reverse)
    (hL : L = ∑ i, x i) (ht : t ∈ Ioo (branch p x hx i).lo (branch p x hx i).hi) :
    t ∈ Ioo 0 L ∧ p.iet x t ∈ Ioo 0 L ∧ t + p.jump x i = p.iet x t := by
  obtain ⟨ht₁,ht₂,hb₁,hb₂⟩ := bounds hp hx hr hL i
  change t ∈ Ioo (position p.top x i) (position p.top x i+x i) at ht
  have he : t ∈ piece p.top x i := ⟨ht.1.le,ht.2⟩
  rw [hp.iet_apply hx he,Rows.jump]
  exact ⟨⟨ht₁.trans_lt ht.1,ht.2.trans_le ht₂⟩,⟨by linarith only [hb₁,ht.1],
    by linarith only [hb₂,ht.2]⟩,rfl⟩

theorem half_branch (hp : p.Valid) (hx : ∀ i, 0 < x i) (hr : p.bottom = p.top.reverse)
    (hL : L = ∑ i, x i) (ht : t ∈ Ioc (branch p x hx i).lo (branch p x hx i).hi) :
    t ∈ Ioc 0 L ∧ t + p.jump x i ∈ Ioc 0 L := by
  obtain ⟨ht₁,ht₂,hb₁,hb₂⟩ := bounds hp hx hr hL i
  change t ∈ Ioc (position p.top x i) (position p.top x i+x i) at ht
  rw [Rows.jump]
  exact ⟨⟨ht₁.trans_lt ht.1,ht.2.trans ht₂⟩,⟨by linarith only [hb₁,ht.1],
    by linarith only [hb₂,ht.2]⟩⟩

end RowArc
end Loom

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
