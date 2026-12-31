module

public import PCoeff.MeterPane

/-! # The area of a strip inside a sampled tower -/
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


namespace Meter
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [MeasurableEq X] [IsFiniteMeasure μ]

open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}

open PathCost Traverse.Region
variable {n₀ m₀ : ℕ} {c₀ r₁ r₂ : ℝ}


theorem pull (Z : Floor W p x z d P) (hm : Measurable (Function.uncurry P))
    (hg : G ⊆ Ico 0 (x l)) (i : Fin k) :
    (Defect.cell Z hm i).pull (inside P p x z l G) =
      if i = l then G ×ˢ Ico 0 (height p z l) else ∅ := by
  ext ⟨a,b⟩
  change ((a ∈ Ico 0 (x i) ∧ b ∈ Ico 0 (height p z i)) ∧
    P (L p x i+a) b ∈ inside P p x z l G) ↔ _
  constructor
  · rintro ⟨⟨ha,hb⟩,u,hu,y,hy,h⟩
    obtain ⟨rfl,rfl,rfl⟩ := coords Z ha (hg hu) hb hy h
    rw [ite_eq_left rfl]
    exact ⟨hu,hy⟩
  split
  · next hi =>
      subst i
      intro h
      exact ⟨⟨hg h.1,h.2⟩,_,h.1,_,h.2,rfl⟩
  exact False.elim

include Z in
theorem area [StandardBorelSpace X] (hc : Calibrated Z hm K)
    (hG : MeasurableSet G) (hg : G ⊆ Ico 0 (x l)) :
    K * μ.real (inside P p x z l G) = volume.real G * height p z l := by
  rw [hc _ (inside_meas Z hm hG hg)]
  simp only [pull Z hm hg]
  rw [Finset.sum_eq_single l,ite_eq_left rfl,Measure.volume_eq_prod,measureReal_prod_prod,
    Real.volume_real_Ico,sub_zero,max_eq_left (Z.high l).le]
  · intro j _ hj
    rw [ite_eq_right hj,measureReal_empty]
  simp

end Meter
end Riding
end Defect
end PMix.Fixed
