module

public import PCoeff.AltoCross
public import PCoeff.AltoTouch

/-! # Two consecutive successful comparisons force a crossing -/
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


namespace Alto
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


theorem pipeline [StandardBorelSpace X] [IsProbabilityMeasure μ]
    (Z : Floor W p x z d P) {d₁ : ℝ} (Z₁ : Floor W r₀ a₀ (undo J z) d₁ P)
    (hc : Calibrated Z₁ hm K) (hk : 0 < K) (h : Walk p J r₀) (hw : Widths J x a₀)
    (hn : l ∉ itinerary J j)
    (h₁ : Plentiful W (inside P p x z l (Ico 0 (x l))) s t a K) (ha : 0 < a)
    (h₂ : Plentiful W (inside P r₀ a₀ (undo J z) j (Ico 0 (a₀ j))) s t b K) (hb : 0 < b) :
    ∀ᵐ q ∂μ, q ∉ miss W s t → W.V.move t q ∉ miss W s t →
      ∃ r ∈ Icc 0 (2*t), ∃ v ∈ Ford.Passage J l j r₀ a₀, W.V.move r q = P (L r₀ a₀ j+v) 0 := by
  have hh := touch h₂ hb (D:=fun _ ↦ True) (Eventually.of_forall fun _ ↦ trivial)
  filter_upwards [touch h₁ ha (Meter.cover hc hk),(W.ver t).quasiMeasurePreserving.ae hh]
    with q hq hq'
  intro h₀ h₀'
  obtain ⟨r,hr,hl,i,u,hu,y,hy,he⟩ := hq h₀
  have hi : W.V.move r q ∈ inside P r₀ a₀ (undo J z) i (Ico 0 (a₀ i)) := ⟨u,hu,y,hy,he⟩
  have hi' := contains Z h hw hl hi
  obtain ⟨v,hv,hv',_⟩ := hq' h₀'
  have hj : W.V.move (t+v-r) (W.V.move r q) ∈ inside P r₀ a₀ (undo J z) j (Ico 0 (a₀ j)) := by
    rwa [← W.V.add,add_sub_cancel,W.V.add]
  obtain ⟨c,hc',w,hw',he'⟩ := cross Z₁ hi' hn hi
    (show 0 ≤ t+v-r by linarith only [hr.2,hv.1]) hj
  exact ⟨r+c,⟨add_nonneg hr.1 hc'.1,by linarith only [hc'.2,hv.2]⟩,w,hw',by rwa [W.V.add]⟩

end Alto
end Riding
end Defect
end PMix.Fixed
