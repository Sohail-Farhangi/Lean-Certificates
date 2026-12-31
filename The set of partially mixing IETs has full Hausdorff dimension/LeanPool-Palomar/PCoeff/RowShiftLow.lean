module

public import PCoeff.RowOpenArc
public import PCoeff.RowDodge

/-! # Separating the lower path while preserving the initial cut -/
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


theorem shift_low (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (hi : PMix.Window.Independent x) (hz : ∀ i, 0 < Suspend.height p z i)
    (hL : L = ∑ i, x i) (ha : a-d ∈ base x)
    (hf : follows p x V (a-d) (b-d)) (hn : 0 < V.length)
    (he : a-d < position p.top x i) (hd : 0 < d) (s : ℝ) (m : ℕ) :
    ∃ u, u < d ∧ a-d+u < position p.top x i ∧
      follows p x V (a-d+u) (b-d+u) ∧ Arc (p.iet x) (a-d+u) (b-d+u) L V.length ∧
      ∀ j ≤ V.length, ∀ l ≤ m, (p.iet x)^[j] (a-d+u) ≠ (p.iet x)^[l] s := by
  have h := (placed_arc hp hx hi hz hL ha hf hn).and (small hd)
  have hw := dodge_all (fun l : Fin (m+1) ↦ (p.iet x)^[l.val] s) (p.iet x) (a-d) V.length
  obtain ⟨u,⟨⟨hu,ha',ht⟩,hd'⟩,hc,hh⟩ := (h.and ((small (sub_pos.mpr he)).and hw)).exists
  refine ⟨u,hd',by linarith only [hc],hu,ha',?_⟩
  intro j hj l hl
  rw [ht j hj]
  exact hh ⟨l,Nat.lt_succ_of_le hl⟩ j hj

end RowArc
end Loom

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
