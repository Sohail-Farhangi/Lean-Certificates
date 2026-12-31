module

public import PCoeff.FerryPreserve
public import PCoeff.MeterWhole
public import PCoeff.MeterClock

/-! # Counting elapsed vertical flights -/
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


theorem vertical (Z : Floor W p x z d P) (hg : |p.jump x l| ≤ x l)
    (hd : Facing β (L p x l) (R p x l)) (ha : Place P p x z q₁ i u)
    (hb : Place P p x z q₂ j v) (ht : 0 ≤ t) (he : W.V.move t q₁ = q₂) :
    ∃ c, 0 ≤ c ∧ Ledger P p x z l β q₁ q₂ c ∧
      (c = 0 → j = l → i = l ∧ ∃ m : ℕ, v-u = m*p.jump x l) := by
  obtain ⟨hu,y,hy,rfl⟩ := ha
  obtain ⟨hv,b,hb,rfl⟩ := hb
  obtain ⟨c,hc,hh,hz⟩ := clocked Z hg hd hu hy hv hb ht he
  refine ⟨c,hc,⟨i,j,u,v,⟨hu,y,hy,rfl⟩,⟨hv,b,hb,rfl⟩,hh⟩,?_⟩
  intro h₀ hj
  obtain ⟨hi,m,hm,_⟩ := hz h₀ hj
  exact ⟨hi,m,hm⟩

theorem Ledger.nonneg (hc : Ledger P p x z l β q₁ q₂ c)
    (Z : Floor W p x z d P) (hx : Independent x)
    (hg : |p.jump x l| ≤ x l) (hd : Facing β (L p x l) (R p x l))
    (ht : 0 ≤ t) (he : W.V.move t q₁ = q₂) : 0 ≤ c := by
  obtain ⟨i,j,u,v,hi,hj,_⟩ := (show Ledger P p x z l β q₁ q₂ c from hc)
  obtain ⟨_,ha,hb,_⟩ := vertical Z hg hd hi hj ht he
  rw [hc.unique Z hx hb]
  exact ha

end Ferry
end Riding
end Defect
end PMix.Fixed
