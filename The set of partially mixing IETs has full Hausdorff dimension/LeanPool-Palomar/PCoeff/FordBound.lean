module

public import PCoeff.FordPassage

/-! # Measurability and launch-width bound for the set of all incoming paths -/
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


namespace Ford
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

open Glen
variable {D : Set ℝ} {m₂ : ℕ}


theorem passage_meas (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (M : List (Arrow (Fin k))) (l i : Fin k) :
    MeasurableSet (Passage M l i p x) := by
  let S := {U : List (Fin k) | i ∉ U ∧ l ∈ unfoldPath M U}
  have he : Passage M l i p x = Ico 0 (x i) ∩ ⋃ U ∈ S,
      {v | follows p x U (L p x i+v-p.jump x ⬝ᵥ vector U) (L p x i+v)} := by
    ext v
    rw [Set.mem_inter_iff,mem_iUnion₂]
    constructor
    · rintro ⟨hv,U,a,hi,hl,hf⟩
      refine ⟨hv,U,⟨hi,hl⟩,?_⟩
      have hh : L p x i+v-p.jump x ⬝ᵥ vector U = a := by
        rw [Edge.endpoint hp hx hf,add_sub_cancel_right]
      rw [Set.mem_ofPred_eq,hh]
      exact hf
    rintro ⟨hv,U,hU,hf⟩
    exact ⟨hv,U,_,hU.1,hU.2,hf⟩
  rw [he]
  exact measurableSet_Ico.inter (MeasurableSet.biUnion (Set.to_countable S) fun U _ ↦
    meas_path p x U ((measurable_const.add measurable_id').sub_const _) (measurable_const.add measurable_id'))

theorem bound (h : Walk p M₀ r₀) (hp : p.Valid) (hw : Widths M₀ x a₀) (l i : Fin k) :
    volume.real (Passage M₀ l i r₀ a₀) ≤
      volume.real (Entries p x l (piece r₀.top a₀ i) (L r₀ a₀ i) (a₀ i) (r₀.jump a₀ i)) :=
  measureReal_mono (cover h hp hw l i) (measure_ne_top_of_subset
    (fun _ hv ↦ hv.1.1) measure_Ico_lt_top.ne)

end Ford
end Riding
end Defect
end PMix.Fixed
