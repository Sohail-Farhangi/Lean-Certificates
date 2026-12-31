module

public import PCoeff.FerryLink

/-! # Positivity for arrivals between disjoint columns -/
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


theorem earlier (Z : Floor W p x z d P) (h : Walk p J r₀) (hw : Widths J x a₀)
    (hl : l ∉ itinerary J j) (hq : Place P r₀ a₀ (undo J z) q j u) :
    ∃ i v, Place P p x z q i v ∧ i ≠ l := by
  obtain ⟨hu,y,hy,rfl⟩ := hq
  rw [← Traverse.cost_label h Z.valid z j] at hy
  obtain ⟨B,i,C,he,hb⟩ := Glen.phase _ hy
  obtain ⟨hf,hh⟩ := locate h Z.valid hw he hu
  refine ⟨i,_,⟨hh,_,hb,by rw [← Riding.climb Z hf,add_sub_cancel]⟩,?_⟩
  rintro rfl
  exact hl (by rw [he]; simp)

theorem link (Z : Floor W p x z d P) (h : Walk p J r₀) (hw : Widths J x a₀)
    (Z₁ : Floor W r₀ a₀ (undo J z) d₀ P) (hl : l ∉ itinerary J j)
    (hg : |p.jump x l| ≤ x l) (hd : Facing β (L p x l) (R p x l))
    (hg' : |r₀.jump a₀ j| ≤ a₀ j) (hd' : Facing γ (L r₀ a₀ j) (R r₀ a₀ j))
    (ha : Place P p x z q₁ l u) (hb : Place P r₀ a₀ (undo J z) q₂ j v)
    (hr : 0 ≤ r) (he : W.V.move r q₁ = q₂) :
    ∃ c₁ c₂, 0 ≤ c₁ ∧ 1 ≤ c₂ ∧ Link W P p x z l β r₀ a₀ (undo J z) j γ q₁ q₂ r c₁ c₂ := by
  obtain ⟨i,a,hi,hn,_⟩ := later Z h hw hl ha
  obtain ⟨o,b,ho,_⟩ := earlier Z h hw hl hb
  obtain ⟨c₁,h₁,h₁',_⟩ := vertical Z hg hd ha ho hr he
  obtain ⟨c₂,h₂,h₂',hz⟩ := vertical Z₁ hg' hd' hi hb hr he
  refine ⟨c₁,c₂,h₁,?_,he,h₁',h₂'⟩
  by_contra! hh
  exact hn (hz (Meter.whole (h₂'.read Z₁ hi hb) h₂ hh) rfl).1

end Ferry
end Riding
end Defect
end PMix.Fixed
