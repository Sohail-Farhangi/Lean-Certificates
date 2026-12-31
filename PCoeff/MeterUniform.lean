module

public import PCoeff.MeterSign

/-! # Uniform coefficient bound without any starting-position restriction -/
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


theorem uniform (Z : Floor W p x z d P) (hd : 0 < d) (hx : Independent x)
    (hu : u ∈ Ico 0 (x i)) (hv : v ∈ Ico 0 (x j))
    (hy : y ∈ Ico 0 (height p z i)) (hb : b ∈ Ico 0 (height p z j))
    (he : W.V.move t (P (L p x i+u) y) = P (L p x j+v) b)
    (hp : P (L p x i+u) y ∉ miss W s t)
    (hs : |s| ≤ x l)
    (hf : Grid f) (hs' : x ⬝ᵥ f = s) (hc : Count x l β i j (v-u) c) :
    |c - Keel.sign β*f l| ≤ 2 := by
  have he' : W.H.move s (P (L p x i+u) y) = P (L p x j+v) b :=
    (show W.H.move s _ = W.V.move t _ from not_not.mp hp).trans he
  rcases signedCorrection Z hd hu hv hy hb he' hs with hm|hm
  · exact margin hx hf hs' hc hm
  obtain ⟨g,hg,hg',hh⟩ := hc
  have h₀ := hm.entry hx ((hf.sub hg).sub (vector_grid [l])) (by
    rw [dotProduct_sub,dotProduct_sub,vector_one,dotProduct_single,mul_one,hs',hg']
    ring)
  simp only [Pi.sub_apply,vector_one,Pi.single_eq_same] at h₀
  rw [abs_le]
  cases β <;> simp only [Keel.sign,PathCost.flag,ite_true,Bool.false_eq_true,ite_false,
    false_and,true_and] at hh ⊢ <;> grind

end Meter
end Riding
end Defect
end PMix.Fixed
