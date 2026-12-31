module

public import PCoeff.PaneRead
public import PCoeff.PaneAdd

/-! # Area transport under a bottom victory -/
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

namespace Stamp

open Prism.Hinge.Strand Prism.Hinge.Thread
variable {l : List (Arrow (Fin k))} {p₁ : Rows (Fin k)}

namespace Pane
variable {I J : Set (ℝ × ℝ)} {r₁ t₁ r₂ t₂ : ℝ}


omit [MeasurableEq X] [IsFiniteMeasure μ] in
theorem bottom (Z : PMix.Zip.Chart W.H P d p x z) (hm : Measurable (Function.uncurry P))
    (T : BottomStep p r₀ x a₀ z b₀ i j d) (hA : MeasurableSet A) :
    ∑ m, read (Function.uncurry P ⁻¹' A) p x z m =
    ∑ m, read (Function.uncurry P ⁻¹' A) r₀ a₀ b₀ m := by
  let I := Function.uncurry P ⁻¹' A
  have hs := hA.preimage hm
  apply sum_eq T.ne
  · have he : extent I (L p x j) 0 (x j) (roof p z j) =
        extent I (L r₀ a₀ j) (roof p z i) (a₀ j) (roof p z j) := by
      rw [← T.real.other _ T.ne.symm]
      apply equal
      intro u hu y _
      simp only [I,mem_preimage,Function.uncurry_apply_pair,zero_add,T.lift_loser Z hu]
    unfold read
    rw [← T.real.len,across hs T.pos.le T.old.le,T.higher,
      add_comm (roof p z j),upward hs (Z.pos i).le (Z.pos j).le,zero_add,
      T.same T.ne,T.real.lose _ T.ne,he,T.real.moved,T.real.other _ T.ne.symm]
    ring
  intro m h₁ h₂
  rw [read,read,T.same h₂,T.real.lose _ h₂,T.real.other _ h₁]

end Pane

end Stamp

end Defect

end PMix.Fixed
