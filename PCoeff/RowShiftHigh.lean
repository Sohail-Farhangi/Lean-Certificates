module

public import PCoeff.RowOpenArc
public import PCoeff.RowDodge

/-! # Placing the upper path away from all reflection centers -/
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


theorem shift_high (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (hi : PMix.Window.Independent x) (hz : ∀ i, 0 < Suspend.height p z i)
    (hL : L = ∑ i, x i) (ha : a ∈ base x)
    (hf : follows p x U a b) (hm : 0 < U.length) :
    ∃ u, 0 < u ∧ follows p x U (a+u) (b+u) ∧
    Arc (p.iet x) (a+u) (b+u) L U.length ∧
    (∀ i, ∀ j < U.length, (p.iet x)^[j] (a+u) ≠ hub p x i) ∧
    ∀ j < U.length, (p.iet x)^[j] (a+u) ≠ L/2 := by
  have h := (placed_arc hp hx hi hz hL ha hf hm).and small_pos
  have h₁ := dodge_all (hub p x) (p.iet x) a U.length
  have h₂ := dodge_all (fun _ : Unit ↦ L/2) (p.iet x) a U.length
  obtain ⟨u,⟨⟨hu,ha',he⟩,hp'⟩,hh,hh'⟩ := (h.and (h₁.and h₂)).exists
  refine ⟨u,hp',hu,ha',?_,?_⟩
  · intro i j hj
    rw [he j hj.le]
    exact hh i j hj.le
  intro j hj
  rw [he j hj.le]
  exact hh' () j hj.le

end RowArc
end Loom

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
