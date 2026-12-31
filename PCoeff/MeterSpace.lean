module

public import PCoeff.MeterWhole
public import PCoeff.MeterClock

/-! # Separated samples of a broad column cost separate entrances -/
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


namespace Meter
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


theorem spaced (Z : Floor W p x z d P) (hx : Independent x)
    (hg : |p.jump x l| ≤ x l) (hf : Keel.Facing β (L p x l) (R p x l))
    (hu : u ∈ Ico 0 (x i)) (hy : y ∈ Ico 0 (height p z i))
    (hv : v ∈ Ico 0 (x l)) (hb : b ∈ Ico 0 (height p z l)) (ht : 0 ≤ t)
    (he : W.V.move t (P (L p x i+u) y) = P (L p x l+v) b)
    (hc : Count x l β i l (v-u) c)
    (hT : 2*(x l*height p z l) ≤ t*|p.jump x l|) : 1 ≤ c := by
  obtain ⟨c',h₀,h₁,h₂⟩ := clocked Z hg hf hu hy hv hb ht he
  have he' := Count.unique hx hc h₁
  subst c'
  by_contra! hn
  obtain ⟨hi,n,h₃,h₄⟩ := h₂ (whole hc h₀ hn) rfl
  subst i
  have h₅ : (n:ℝ)*|p.jump x l| < x l := by
    rw [← Nat.abs_cast (R:=ℝ) n,← abs_mul,← h₃,abs_lt]
    constructor <;> linarith only [hu.1,hv.1,hu.2,hv.2]
  have h₆ : t ≤ n*height p z l+height p z l := by linarith only [h₄,hy.1,hb.2]
  linarith only [hT,mul_lt_mul_of_pos_right h₅ (Z.high l),
    mul_le_mul_of_nonneg_right h₆ (abs_nonneg (p.jump x l)),
    mul_le_mul_of_nonneg_right hg (Z.high l).le]

end Meter
end Riding
end Defect
end PMix.Fixed
