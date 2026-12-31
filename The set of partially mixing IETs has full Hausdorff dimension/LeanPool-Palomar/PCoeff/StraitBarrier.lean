module

public import PCoeff.StraitClosed

/-! # High area makes a narrow exceptional set on the strip -/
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


namespace Strait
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

open Patrol Matrix
variable {J : List (Arrow (Fin k))}

open Glen

variable {q₁ q₂ q₃ q₄ : X} {γ : Bool} {d₀ : ℝ}

variable {j₁ j₂ : ℤ} {s₂ t₁ t₂ : ℝ}

open Traverse.Bank Chime

open Prism.Hinge.Strand.Gate.Bay
variable {a₁ a₂ δ : ℝ} {j₃ j₄ : ℤ}

open Ferry
variable {a₃ a₄ : ℝ} {n₁ n₂ n₃ : ℕ}

variable {S D I B₀ : Set ℝ} {L₀ : List (Fin k)}

variable {T Y : ℝ → ℝ}

open Firth
variable {E : Set ℝ} {s₃ c₃ a₅ : ℝ}


omit [IsFiniteMeasure μ]
theorem patch_ok (Z : Floor W p x z d P) (hA : Calibrated Z hm K) (hK : 0 ≤ K)
    (hg : 4*|p.jump x l| ≤ x l) (hg' : 0 < |p.jump x l|)
    (hs : 4*(N*|s|) ≤ x l) (he : error W s t ≤ e)
    (hh : 64*K*N*e ≤ x l*height p z l) :
    8*volume.real (strip p x l \ patch W P p x l s t N) ≤ |p.jump x l| := by
  have h := (patch_miss (hm:=hm) (W:=W) p x l s t N).trans (Ferry.bill Z hA hK hg hg' hs he)
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 8)).trans ?_
  rw [Ferry.price,← mul_div_assoc,div_le_iff₀ (mul_pos (Z.widths l) (Z.high l))]
  linarith only [mul_le_mul_of_nonneg_right hh hg'.le]

theorem Setting.barrier
    (H₁ : Setting Z J r₀ a₀ l j β γ s N M₁)
    (Z₁ : Floor W r₀ a₀ (undo J z) d₀ P)
    (hu : u ∈ clear W P p x l s t N) (hv : v ∈ clear W P r₀ a₀ j s t N)
    (hc : Link W P p x z l β r₀ a₀ (undo J z) j γ
      (P (L p x l+u) 0) (P (L r₀ a₀ j+v) 0) r c₁ c₂)
    (h₂ : 0 < c₂)
    (hA : Calibrated Z hm K) (hB : Calibrated Z₁ hm K) (hK : 0 ≤ K)
    (he : error W s t ≤ e)
    (hh : 64*K*N*e ≤ x l*height p z l)
    (hh' : 64*K*N*e ≤ a₀ j*height r₀ (undo J z) j) : False := by
  have hI := patch_meas (hm:=hm) (W:=W) p x l s t N
  have hD := patch_meas (hm:=hm) (W:=W) r₀ a₀ j s t N
  have hd := screen Z.valid Z.widths H₁.broad hI sdiff_subset hD
  exact H₁.closed Z₁ hI rfl hd rfl
    (patch_ok Z hA hK H₁.broad H₁.pos H₁.room he hh)
    (patch_ok Z₁ hB hK H₁.broad' H₁.pos' H₁.room' he hh') hu hv hc h₂

end Strait
end Riding
end Defect
end PMix.Fixed
