module

public import PCoeff.GlenThrough
public import PCoeff.RidingTest

/-! # Following an arbitrary last-visit word at every final phase -/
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


theorem span (Z : Floor W p x z d P) (hg : 4*|p.jump x l| ≤ x l)
    (hf : Keel.Facing β (L p x l) (R p x l))
    (hu : u ∈ Gust.Bank x p l) (hu' : u ∉ F)
    (he : u + n₁ * p.jump x l = a)
    (h : follows p x (l::U) (L p x l+a) (L p x j+v)) (hU : l ∉ U)
    (hj : j ≠ l) (hv : v ∈ Ico 0 (x j)) (hy : y ∈ Ico 0 (height p z j)) :
    P (L p x j+v) y ∈ Gust.Span W p x z P l β F := by
  have hu₀ : u ∈ Ico 0 (x l) :=
    ⟨by linarith only [hu.1,Z.widths l],by linarith only [hu.2,hg,Z.widths l]⟩
  have ha : a ∈ Ico 0 (x l) := by
    rw [follows] at h
    have hh : L p x l+a ∈ Ico (L p x l) (L p x l+x l) := h.1
    exact ⟨by linarith only [hh.1],by linarith only [hh.2]⟩
  have hc := through Z.valid Z.widths (by linarith only [hg,Z.widths l]) hf hj ha hv h hU
  let r := (n₁:ℝ)*height p z l + (Edge.cost (height p z) (l::U) + y)
  have ht : 0 ≤ r := add_nonneg (mul_nonneg (by positivity) (Z.high _).le)
    (add_nonneg (Edge.cost_nn Z.high _) hy.1)
  have hr : W.V.move r (P (L p x l+u) 0) = P (L p x j+v) y := by
    unfold r
    rw [W.V.add,Wake.roll Z (N:=n₁) hu₀ (by rwa [he]),he,
      Z.up,zero_add,Riding.climb Z h]
  refine ⟨u,hu,hu',r,ht,⟨j,v,y,hv,hy,hr,?_⟩,hr⟩
  rw [show v-u = n₁*p.jump x l+(v-a) by linarith only [he]]
  simpa only [zero_add] using (turns Z l β n₁).join hc

end Glen
end Riding
end Defect
end PMix.Fixed
