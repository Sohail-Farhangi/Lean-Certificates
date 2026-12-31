module

public import PCoeff.PortsSigned

/-! # A uniform two-branch test for the principal letter -/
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

omit [MeasurableEq X] [IsFiniteMeasure μ]

namespace Ports
open Prism
variable {l h : Fin k}

open Barrier
variable {ε : ℝ}

variable (T : Deal p x z i B C ε)

include T

theorem Deal.signed_all (hf : Solitary p) (hj : j ∈ C)
    (hs : ∑ l, z l ≤ height p z i) (hs₀ : 0 ≤ ∑ l, z l) :
    alpha p x i j * |z j - L p z i| ≤ 2*ε := by
  by_cases ht : Terminal p.bottom j
  · exact T.signed_close hf hj ht hs
  obtain ⟨o,ho⟩ := terminal_of (T.last.valid.2.2 j).2
  have hn : j ≠ o := by rintro rfl; exact ht ho
  obtain ⟨l,hl⟩ := ho.next T.last.valid.2.1 (fun l ↦ (T.last.valid.2.2 l).2) hn
  have hz : R p z j + z j ≤ 0 := by
    have h' : R p z l = R p z j + z j := hl z
    exact h'.symm.le.trans (neg_nonneg.mp (T.room.2 l))
  have hh := T.shear_overlap hf hj
  rw [max_eq_right (sub_nonneg.mpr hs),height_roof,height_roof,roof,roof] at hh
  have ha : 0 ≤ alpha p x i j := measureReal_nonneg
  have hv := T.upper_size hf hj
  have hu := mul_nonneg ha (show 0 ≤ L p z j from T.room.1 j)
  rcases le_total (L p z i) (z j) with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [T.dominant_gap hj,hh,hu,mul_le_mul_of_nonneg_left (hz.trans hs₀) ha]
  rw [abs_of_nonpos (sub_nonpos.mpr h)]
  linarith only [hv,T.positive]

theorem Deal.two_tests (hf : Solitary p) (hj : j ∈ C) (hs₀ : 0 ≤ ∑ l, z l) :
    alpha p x i j * |z j - L p z i| ≤ 2*ε ∨ height p z j * x j ≤ ε := by
  rcases le_total (∑ l, z l) (height p z i) with h|h
  · exact Or.inl (T.signed_all hf hj h hs₀)
  exact Or.inr (T.small_height hf hj h)

end Ports

end Riding

end Defect

end PMix.Fixed
