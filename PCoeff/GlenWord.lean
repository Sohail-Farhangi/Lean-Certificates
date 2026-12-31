module

public import PCoeff.GlenAccess
public import PCoeff.TraversePrefix
public import PCoeff.EdgeJump

/-! # One exceptional translate per return word meeting the earlier column -/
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


namespace Glen
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [MeasurableEq X] [IsFiniteMeasure μ]

open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet PathCost
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}

open Prism RankBand.Harbor RankBand.Harbor.Flint Prism.Hinge.Strand.Gate Traverse.Region Matrix
variable {n₁ : ℕ} {M₀ : List (Arrow (Fin k))}

open Windward Gust
variable {n₂ : ℤ} {ε : ℝ}


theorem final_occurrence (hl : l ∈ U) : ∃ B C, U = B ++ l::C ∧ l ∉ C := by
  induction U with
  | nil => simp at hl
  | cons i U ih =>
    by_cases h : l ∈ U
    · obtain ⟨B,C,he,hc⟩ := ih h
      exact ⟨i::B,C,by rw [he]; rfl,hc⟩
    obtain rfl := (List.mem_cons.mp hl).resolve_right h
    exact ⟨[],U,rfl,h⟩

theorem one_word (hp : p.Valid) (hx : ∀ i, 0 < x i) (hl : l ∈ U) :
    ∃ c : ℝ, ∀ a b, follows p x U a b → b+c ∉ G → Access p x l G b := by
  obtain ⟨B,C,rfl,hC⟩ := final_occurrence hl
  refine ⟨-(p.jump x ⬝ᵥ vector (l::C))-L p x l,?_⟩
  intro a b h hb
  obtain ⟨w,_,hw⟩ := Traverse.cut_word h
  refine ⟨w-L p x l,?_,C,hC,by rwa [add_sub_cancel]⟩
  rw [Edge.endpoint hp hx hw,show w+p.jump x ⬝ᵥ vector (l::C) +
    (-(p.jump x ⬝ᵥ vector (l::C))-L p x l) = w-L p x l by ring] at hb
  exact hb

end Glen
end Riding
end Defect
end PMix.Fixed
