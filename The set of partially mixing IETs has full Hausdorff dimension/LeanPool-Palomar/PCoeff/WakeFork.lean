module

public import PCoeff.CapeRun
public import PCoeff.TorusBins

/-! # A change of landing interval gives an exact endpoint hit -/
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


namespace Wake
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [MeasurableEq X] [IsFiniteMeasure μ]


theorem next (Z : Floor W p x z d P) (hu : u ∈ Ico 0 (x i))
    {j : Fin k} (he : R p x i+u = L p x j+v) (y : ℝ) :
    W.V.move (height p z i-y) (P (L p x i+u) y) = P (L p x j+v) 0 := by
  rw [Z.up,add_sub_cancel,height_roof,← he,← Z.over i _ hu,add_zero]

theorem fork (Z : Floor W p x z d P) (hu : u ∈ Ico 0 (x i))
    (hv : v ∈ Ico 0 (x i)) (huv : u ≤ v) (y : ℝ) :
    (∃ j a b, a ∈ Ico 0 (x j) ∧ b ∈ Ico 0 (x j) ∧
      R p x i+u = L p x j+a ∧ R p x i+v = L p x j+b) ∨
    (∃ a ∈ Ioc u v, ∃ l, W.V.move (height p z i-y) (P (L p x i+a) y) = P (L p x l) 0) := by
  obtain ⟨j,b,hb,he,_⟩ := Keel.step Z hv y
  rcases le_or_gt (L p x j) (R p x i+u) with ha|ha
  · exact .inl ⟨j,R p x i+u-L p x j,b,
      ⟨sub_nonneg.mpr ha,by linarith only [hb.2,he,huv]⟩,hb,by rw [add_sub_cancel],he⟩
  let a := L p x j - R p x i
  have hu' : u < a := by unfold a; linarith only [ha]
  have hv' : a ≤ v := by unfold a; linarith only [he,hb.1]
  refine .inr ⟨a,⟨hu',hv'⟩,j,?_⟩
  simpa only [add_zero] using Wake.next Z (i:=i) (u:=a) (j:=j) (v:=0)
    ⟨hu.1.trans hu'.le,hv'.trans_lt hv.2⟩ (by unfold a; ring) y

end Wake
end Riding
end Defect
end PMix.Fixed
