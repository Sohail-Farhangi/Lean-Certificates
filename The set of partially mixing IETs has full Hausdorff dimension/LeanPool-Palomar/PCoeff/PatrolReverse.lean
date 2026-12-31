module

public import PCoeff.PatrolFare

/-! # Reverse the observation interval by translating its initial point -/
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


namespace Patrol
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}



open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}

open PathCost Traverse.Region
variable {n₀ m₀ : ℕ} {c₀ r₁ r₂ : ℝ}

open Meter


variable {D : Set X}

theorem Plentiful.reverse (h : Plentiful W A s t a K)
    (ha : MeasurableSet A) (hd : MeasurableSet D) (hK : 0 ≤ K) (ha' : 0 ≤ a)
    (hl : ∀ r ∈ Icc 0 t, μ.real (A ∩ W.V.move r ⁻¹' D) ≤ b) :
    a*μ.real D ≤ a*error W s t + 24*K*b := by
  rw [← (W.ver t).measureReal_preimage hd.nullMeasurableSet]
  refine h.bound ha (hd.preimage (W.ver _).measurable) hK ha' ?_
  intro r hr
  have hh : W.V.move t ⁻¹' D ∩ W.V.move r ⁻¹' A =
      W.V.move r ⁻¹' (A ∩ W.V.move (t-r) ⁻¹' D) := by
    ext q
    simp only [Set.mem_inter_iff,mem_preimage,← W.V.add,add_sub_cancel]
    exact and_comm
  rw [hh,(W.ver r).measureReal_preimage (ha.inter
    (hd.preimage (W.ver _).measurable)).nullMeasurableSet]
  exact hl (t-r) ⟨sub_nonneg.mpr hr.2,sub_le_self _ hr.1⟩

end Patrol
end Riding
end Defect
end PMix.Fixed
