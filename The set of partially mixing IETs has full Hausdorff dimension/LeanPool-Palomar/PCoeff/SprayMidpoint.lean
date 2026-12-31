module

public import PCoeff.SprayExtract
public import PCoeff.TraversePair

/-! # Looking at both halves of a vertical avoidance interval -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed









namespace Defect
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
variable {X : Type*} [MeasurableSpace X] [MeasurableEq X] {μ : Measure X} [IsFiniteMeasure μ]
  {W : Axes μ} {k : ℕ} {p : Rows (Fin k)} {x z : Fin k → ℝ} {i j : Fin k}
  {d K M s t a b u v y : ℝ} {P : ℝ → ℝ → X}

open PMix.Fixed.Order
variable {m : Marks p} {g e : ℝ}

open scoped Matrix
variable {f : Fin k → ℝ} {hm : Measurable (Function.uncurry P)}
  {Z : Floor W p x z d P} {q : X} {r : ℝ} {w : List (Fin k)}


variable {r₀ : Rows (Fin k)} {e₀ : Arrow (Fin k)} {A : Set X} {G F : Set ℝ}
  {a₀ b₀ z₀ : Fin k → ℝ} {j₀ i₀ : Fin k} {s₀ : ℝ}

namespace Riding

open Prism.Hinge.Strand PMix.Sectors
variable {H : Motion X} {B C : List (Fin k)} {o : Fin k}

open Prism.Hinge
variable {c : ℝ} {U V : List (Fin k)}

open Absolute.Frame PMix.Window
variable {n m₁ : Fin k}


namespace Spray
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}



open Wake Prism.Shape Traverse.Region Return
variable {J D n₁ : ℕ} {M₀ : List (Arrow (Fin k))}


def Close (z : Fin k → ℝ) (l : Fin k) (r : ℝ) (U : List (Fin k)) (y : ℝ) :=
  ∃ A B, U = A ++ l::B ∧ |Edge.cost z A - y| ≤ r

def Dense (z : Fin k → ℝ) (l : Fin k) (r : ℝ) (U : List (Fin k)) :=
  ∀ y ∈ Ico 0 (Edge.cost z U), Close z l r U y

theorem dense_of_short (hz : ∀ i, 0 < z i) (hl : l ∈ U) (hu : Edge.cost z U ≤ r) :
    Dense z l r U := by
  obtain ⟨A,B,rfl⟩ := List.append_of_mem hl
  intro y hy
  refine ⟨A,B,rfl,abs_le.mpr ⟨?_,?_⟩⟩
  · linarith only [cost_nn hz A,hy.2,hu]
  rw [cost_add] at hu
  linarith only [cost_nn hz (l::B),hy.1,hu]

omit [MeasurableEq X] [IsFiniteMeasure μ] in
theorem midpoint (Z : Floor W p x z d P) (h : Walk p M₀ r₀) (hw : Widths M₀ x a₀)
    (ha : a ∈ piece r₀.top a₀ i) (hq : W.V.move r q = P a y)
    (hc : Close (height p z) l r (itinerary M₀ i) y) :
    ¬ Avoid W P p x z l (2*r) q := by
  obtain ⟨A,B,hU,hc⟩ := hc
  have hv := read_letter h Z.valid hw ha
  rw [hU] at hv
  obtain ⟨b,hA,hB⟩ := Traverse.cut_word hv
  rw [follows] at hB
  have hb : b ∈ Ico (L p x l) (L p x l+x l) := hB.1
  intro hq'
  refine hq' (b-L p x l) ⟨sub_nonneg.mpr hb.1,by linarith only [hb.2]⟩ 0 ⟨le_rfl,Z.high _⟩
    (r+(Edge.cost (height p z) A-y)) ⟨by linarith only [(abs_le.mp hc).1],
      by linarith only [(abs_le.mp hc).2]⟩ ?_
  rw [W.V.add,hq,Z.up,add_sub_cancel,add_sub_cancel,Z.word hA]

end Spray
end Riding
end Defect
end PMix.Fixed
