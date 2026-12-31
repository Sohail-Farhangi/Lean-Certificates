module

public import PCoeff.WindSelect
public import PCoeff.WindStain

/-! # First excursions of arbitrary duration with one fixed exceptional set -/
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


namespace Windward
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [MeasurableEq X] [IsFiniteMeasure μ]

open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet PathCost
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}


variable {n₁ : ℕ}

theorem sweep (Z : Floor W p x z d P) (hd : 0 < d)
    (hx : Independent x) (hk : k < N) (hg : |p.jump x l| ≤ x l)
    (hf : Keel.Facing β (L p x l) (R p x l))
    (hm : Windward.Match β N n₁ |s| (p.jump x l)) (hu : room (x l) (need N*|s|) u)
    (hy : y ∈ Ico 0 (height p z l)) (hr : 0 ≤ r)
    (ho : PathCost.Open W P p x z l β u y r)
    (h₁ : P (L p x l+u) y ∉ stain W s t (-(n₁:ℝ)*height p z l) (N*N))
    (h₂ : W.V.move r (P (L p x l+u) y) ∉ stain W s t (-(n₁:ℝ)*height p z l) (N*N)) :
    W.V.move r (P (L p x l+u) y) ∉ miss W (-(n₁:ℝ)*p.jump x l) (-(n₁:ℝ)*height p z l) := by
  obtain ⟨m,s',hs,ha,hM,he,hv⟩ := hm
  have hR : room (x l) (|p.jump x l|+N*|m*s'|+|-(n₁:ℝ)*p.jump x l|) u :=
    ⟨hv.trans hu.1,(add_le_add_right hv _).trans_lt hu.2⟩
  obtain ⟨hu',hv',h₃⟩ := margins (abs_nonneg _) hR
  have hc := not_or.mp h₁
  have hc' := not_or.mp h₂
  refine ho.transport Z hd hx hg hf hu' hv' hy hr hk h₃ rfl he rfl ha
    (Nat.mul_le_mul_left _ hM) ?_ ?_
  · rw [hs]
    exact PathCost.follow hc.1 hc'.1
  rw [hs,Z.along l _ _ _ hu' hv' (by rw [← height_roof]; exact hy)]
  rw [neg_mul,show -(↑n₁*p.jump x l) = (↑(-(n₁:ℤ)):ℝ)*p.jump x l by simp,← signed_roll Z hu'
    (by simpa using hv'),Int.cast_neg,Int.cast_natCast]
  apply PathCost.follow (t:=t) hc.2
  rw [← W.V.add,add_comm,W.V.add]
  exact hc'.2

end Windward
end Riding
end Defect
end PMix.Fixed
