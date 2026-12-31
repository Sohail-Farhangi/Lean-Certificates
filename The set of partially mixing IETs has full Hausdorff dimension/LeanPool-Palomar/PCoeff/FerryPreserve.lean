module

public import PCoeff.FerryLedger
public import PCoeff.FerrySlide

/-! # Simultaneous slides preserve exact entry counts -/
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


namespace Ferry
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

open Meter

open Patrol Matrix
variable {J : List (Arrow (Fin k))}

open Glen

variable {q₁ q₂ q₃ q₄ : X} {γ : Bool} {d₀ : ℝ}


theorem Ledger.unique (hc : Ledger P p x z l β q₁ q₂ c)
    (Z : Floor W p x z d P) (hx : Independent x)
    (hc' : Ledger P p x z l β q₁ q₂ c₁) : c = c₁ := by
  obtain ⟨m,o,a,b,hm,ho,h⟩ := hc'
  exact Count.unique hx (hc.read Z hm ho) h

theorem Ledger.slide (hc : Ledger P p x z l β q₁ q₂ c)
    (Z : Floor W p x z d P) (ha : Slide P p x z l s q₁ q₃)
    (hb : Slide P p x z l s q₂ q₄) : Ledger P p x z l β q₃ q₄ c := by
  obtain ⟨i,m,u,a,hu,ha,h₁,hm⟩ := ha
  obtain ⟨j,o,v,b,hv,hb,h₂,ho⟩ := hb
  have h₀ := hc.read Z hu hv
  have he : flag β l i = flag β l m := by simp [flag,h₁]
  have he' : flag β l j = flag β l o := by simp [flag,h₂]
  refine ⟨m,o,a,b,ha,hb,?_⟩
  have h := (PathCost.mute hm.neg he.symm).join (h₀.join (PathCost.mute ho he'))
  rwa [show -(a-u-s)+(v-u+(b-v-s)) = b-a by ring,zero_add,add_zero] at h

end Ferry
end Riding
end Defect
end PMix.Fixed
