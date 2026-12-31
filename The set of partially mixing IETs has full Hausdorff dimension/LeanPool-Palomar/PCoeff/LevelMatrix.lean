module

public import PCoeff.Level

/-! # The level certificate is the specified integral matrix at the central letter -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Return
open PMix.Rauzy Pressure Matrix Finset Real
open scoped Matrix
variable {k N n m : ℕ} {r p : Rows (Fin k)} {A J l v : List (Arrow (Fin k))}

variable (C : Cut r A J)

open Radial Radial.Upper PMix.SectionMap
variable {x y z : Space k}

open PMix.Tree PMix.Tree.Branches
variable {a δ c : ℝ}

variable (M : Margin r A J a)

open Suspend PMix.Marker
variable (hs : Standard r) (hc : Clean (A++J))

open PMix.Fixed.Clock
variable {d : ℝ}

open Edge PMix.Fixed.Clock.Score
variable {B u b : ℝ} {f : Space k} {w : Block r A J n}

open PMix.Fixed.Order
variable {g : Gaps r A J} {H : Block r A J 1} {i j : Fin k}

variable (hb : Bent r) (hw : Swept r A)

open PMix.Fixed.Pencil


def matCost (H : Block r A J 1) :=
  ((sizeBound r (depth A H):ℝ) + formBound r) * Speed.length (spell H)

include C hs

theorem level_certificate (hx : x ∈ slice J) (hf : Short H f)
    (hu : u ∈ Set.Ioo (0:ℝ) 1) (y : Space k) :
    ∃ F : Mat k, (∀ i j, |(F i j:ℝ)| ≤ sizeBound r (depth A H)) ∧
      (∀ i j, |realForm r u H F i j| ≤ matCost H) ∧
      level H u x y f = y ⬝ᵥ (realForm r u H F *ᵥ x) := by
  obtain ⟨F,hF,he⟩ := residual_pair hs (scene_pos C H hx) (short_words C hs hf) u y
  refine ⟨F,hF,post_bound (C.loop H) (add_nonneg (Nat.cast_nonneg _) (formBound_nn r))
    (defect_bound r hu hF),?_⟩
  rw [level,he,realForm,← mulVec_mulVec]
  rfl

end Return

end PMix.Fixed
