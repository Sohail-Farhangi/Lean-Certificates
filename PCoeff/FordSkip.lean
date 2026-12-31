module

public import PCoeff.FordLand
public import PCoeff.EdgeExcursion

/-! # Skipping a later label avoids its whole base interval in the earlier word -/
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


theorem skip (h : Walk p M₀ r₀) (hp : p.Valid) (hw : Widths M₀ x a₀)
    (hf : follows r₀ a₀ U a b) (hi : i ∉ U) (hn : N < (unfoldPath M₀ U).length) :
    (p.iet x)^[N] a ∉ piece r₀.top a₀ i := by
  induction U generalizing N a with
  | nil => simp [unfoldPath] at hn
  | cons j U ih =>
    rw [follows] at hf
    have hr := h.valid hp
    have hx := (h.width_iff.mp hw).1
    have ht := (h.tower hp hw hf.1).1
    by_cases h₀ : N < (itinerary M₀ j).length
    · intro hv
      rcases Nat.eq_zero_or_pos N with rfl|hN
      · have he := piece_unique hx hv hf.1 (hr.2.2 i).1 (hr.2.2 j).1
        exact hi (List.mem_cons.mpr (Or.inl he))
      exact ht.2.2.2.2 _ hN h₀ (piece_subset_base hr.1 (fun j ↦ (hr.2.2 j).1) hx i hv)
    change N < (itinerary M₀ j ++ unfoldPath M₀ U).length at hn
    rw [List.length_append] at hn
    have hs := ih hf.2 (fun h' ↦ hi (List.mem_cons_of_mem _ h'))
      (N:=N-(itinerary M₀ j).length) (by omega)
    rw [show N = (N-(itinerary M₀ j).length)+(itinerary M₀ j).length by omega,
      Function.iterate_add_apply,ht.2.2.1]
    exact hs

end Ford
end Riding
end Defect
end PMix.Fixed
