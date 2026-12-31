module

public import PCoeff.AltoTurns

/-! # Detecting a nonzero entry from a positive successful core -/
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


theorem active [StandardBorelSpace X] [IsProbabilityMeasure μ] (Z : Floor W p x z d P)
    (hc : Calibrated Z hm K) (hk : 0 ≤ K)
    (hx : Independent x) (hg : |p.jump x l| ≤ x l) (ht : 0 ≤ t)
    (hw : 4*|s| ≤ x l)
    (hb : 2*K*error W s t < x l*height p z l)
    (hd : |s| *height p z l < t*|p.jump x l|)
    (hf : Grid f) (hs : x ⬝ᵥ f = s) : f l ≠ 0 := by
  intro hl
  have hm' : Ico |s| (x l-|s|) ⊆ Ico 0 (x l) :=
    Ico_subset_Ico (abs_nonneg _) (sub_le_self _ (abs_nonneg _))
  have hh := area (l:=l) hc measurableSet_Ico hm'
  rw [Real.volume_real_Ico,max_eq_left (by linarith only [hw,abs_nonneg s])] at hh
  have h₀ : inside P p x z l (Ico |s| (x l-|s|)) ⊆ miss W s t := by
    rintro _ ⟨u,hu,y,hy,rfl⟩ he
    have hv : u+s ∈ Ico 0 (x l) :=
      ⟨by linarith only [hu.1,neg_le_abs s],by linarith only [hu.2,le_abs_self s]⟩
    obtain ⟨n,hn,hr⟩ := turns Z hx hg ht (hm' hu) hv hy (not_not.mpr he) hf hs hl
    rw [hn,hr,abs_mul,Nat.abs_cast] at hd
    linarith only [hd]
  unfold error at hb
  linarith only [hb,hh,mul_le_mul_of_nonneg_left (measureReal_mono (μ:=μ) h₀) hk,
    mul_le_mul_of_nonneg_right hw (Z.high l).le]

end Alto
end Riding
end Defect
end PMix.Fixed
