module

public import PCoeff.WindPair
public import PCoeff.DefectDomination

/-! # Failure of a prescribed horizontal shift is constant along a run -/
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


namespace Gust
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [MeasurableEq X] [IsFiniteMeasure μ]

open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet PathCost
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}

open Prism RankBand.Harbor RankBand.Harbor.Flint Prism.Hinge.Strand.Gate Traverse.Region Matrix
variable {n₁ : ℕ}

open Windward
variable {n₂ : ℤ} {ε : ℝ}


theorem run (Z : Floor W p x z d P)
    (hu : u ∈ Ico 0 (x i)) (hv : u + n₂ * p.jump x i ∈ Ico 0 (x i)) (y b : ℝ) :
    W.V.move (n₂*height p z i+(b-y)) (P (L p x i+u) y) =
      P (L p x i+(u+n₂*p.jump x i)) b := by
  rw [W.V.add,signed_roll Z hu hv,Z.up,add_sub_cancel]

theorem failure (Z : Floor W p x z d P)
    (hu : u ∈ Ico 0 (x i)) (hu' : u+s ∈ Ico 0 (x i))
    (hv : v ∈ Ico 0 (x i)) (hv' : v+s ∈ Ico 0 (x i))
    (hy : y ∈ Ico 0 (height p z i)) (hb : b ∈ Ico 0 (height p z i))
    (he : v = u+n₂*p.jump x i) :
    P (L p x i+u) y ∈ miss W s t ↔ P (L p x i+v) b ∈ miss W s t := by
  subst v
  rw [add_right_comm u _ s] at hv'
  unfold miss
  simp only [mem_ofPred_eq]
  rw [Z.along i _ _ _ hu hu' (by rwa [← height_roof]),
    Z.along i _ s _ hv (by rwa [add_right_comm u _ s]) (by rwa [← height_roof])]
  rw [add_right_comm u _ s,← run Z hu' hv' y,← run Z hu hv y,← W.V.add,
    add_comm (_ + _) t,W.V.add t,Ne,Ne,Equiv.apply_eq_iff_eq]

end Gust
end Riding
end Defect
end PMix.Fixed
