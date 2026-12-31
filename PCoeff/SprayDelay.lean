module

public import PCoeff.SprayFar
public import PCoeff.RidingTest

/-! # A combinatorial estimate for a finite avoidance window -/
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


def Fast (p : Rows (Fin k)) (x z : Fin k → ℝ) (l : Fin k) (r : ℝ) (i : Fin k) (u : ℝ) :=
  i = l ∨ ∃ V b, follows p x V (L p x i+u) b ∧ b ∈ piece p.top x l ∧
    Edge.cost (height p z) V ∈ Icc (height p z i) r

def slow (p : Rows (Fin k)) (x z : Fin k → ℝ) (l : Fin k) (r : ℝ) (i : Fin k) :=
  {u ∈ Ico 0 (x i) | ¬ Fast p x z l r i u}

def delay (p : Rows (Fin k)) (x z : Fin k → ℝ) (l : Fin k) (r : ℝ) :=
  ∑ i, volume.real (slow p x z l r i)*height p z i

omit [MeasurableEq X] [IsFiniteMeasure μ] in
theorem late (Z : Floor W p x z d P) (hr : 0 ≤ r)
    (hu : u ∈ Ico 0 (x i)) (hy : y ∈ Ico 0 (height p z i))
    (ha : Avoid W P p x z l r (P (L p x i+u) y)) :
    u ∈ slow p x z l r i := by
  refine ⟨hu,?_⟩
  rintro (hi|⟨V,b,hV,hb,hc⟩)
  · exact ha.other hr hu hy hi
  change b ∈ Ico (L p x l) (L p x l+x l) at hb
  refine ha (b-L p x l) ⟨sub_nonneg.mpr hb.1,by linarith only [hb.2]⟩ 0 ⟨le_rfl,Z.high _⟩
    (Edge.cost (height p z) V-y) ⟨sub_nonneg.mpr (hy.2.le.trans hc.1),
      (sub_le_self _ hy.1).trans hc.2⟩ ?_
  rw [Z.up,add_sub_cancel,add_sub_cancel,Z.word hV]

end Spray
end Riding
end Defect
end PMix.Fixed
