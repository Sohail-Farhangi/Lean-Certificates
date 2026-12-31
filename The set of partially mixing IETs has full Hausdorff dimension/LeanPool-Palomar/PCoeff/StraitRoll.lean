module

public import PCoeff.StraitDimmed
public import PCoeff.AltoReady

/-! # Rolling a visit to a good base point within a controlled time -/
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


theorem roll_base (Z : Floor W p x z d P) (hg : 0 < |p.jump x l|)
    (hg' : 4*|p.jump x l| ≤ x l) (ht : 0 < t)
    (hA : x l*height p z l ≤ K) (hB : K ≤ 8*(t*|p.jump x l|))
    (hr : r ∈ Icc 0 (5*t))
    (hh : W.V.move r q ∈ inside P p x z l (Ico 0 (x l)) \
      inside P p x z l (dimmed W P p x l s t N)) :
    ∃ a ∈ Icc (-20*t) (20*t), ∃ u ∈ clear W P p x l s t N,
      W.V.move a q = P (L p x l+u) 0 := by
  obtain ⟨⟨u,hu,y,hy,he⟩,h⟩ := hh
  have h₀ : u ∉ dimmed W P p x l s t N := fun h' ↦ h ⟨u,h',y,hy,he⟩
  obtain ⟨v,hv,m,he',hm⟩ := unshaded hu hg hg' h₀
  have hz := Z.high l
  have ha : |(m:ℝ)*height p z l| ≤ 8*t := by
    rw [abs_mul,abs_of_pos hz]
    apply le_of_mul_le_mul_right _ hg
    linarith only [mul_le_mul_of_nonneg_right hm hz.le,hA,hB]
  have hb : height p z l ≤ 8*t := by
    apply le_of_mul_le_mul_right _ hg
    linarith only [mul_le_mul_of_nonneg_right hg' hz.le,hA,hB,mul_pos hg hz]
  refine ⟨r + -y + m*height p z l,?_,v,hv,?_⟩
  · rw [abs_le] at ha
    constructor <;> linarith only [hr.1,hr.2,hy.1,hy.2,ht,ha.1,ha.2,hb]
  rw [W.V.add,W.V.add,he,Z.up,add_neg_cancel]
  exact (Chime.Run.roll Z hu (situated hg' hv.1) he' false).1

end Strait
end Riding
end Defect
end PMix.Fixed
