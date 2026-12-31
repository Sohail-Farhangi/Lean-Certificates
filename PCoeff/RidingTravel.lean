module

public import PCoeff.RidingNext

/-! # The symbolic step agrees with the horizontal motion -/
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


omit [MeasurableSpace X] [MeasurableEq X] in
theorem Next.travel (hn : Next p z i j r) (Z : PMix.Zip.Chart H P d p x z)
    (hp : p.Valid) (hd : 0 < d) (hx : ∀ j, 0 < x j) (hr : Here p z i r) :
    Here p z j (r-z i) ∧ AtEdge H P p x i (L p z i+r) (P (L p x j) (L p z j+(r-z i))) := by
  rcases hn with ⟨h,ha⟩ | ⟨h,ha | ⟨hi,o,ho,ha⟩⟩
  · have he : R p z j = R p z i + z i := ha _
    have ht : L p z j + (r-z i) = roof p z j + (L p z i+r-roof p z i) := by
      unfold roof
      linarith
    refine ⟨⟨add_nonneg (Z.above _) h,?_⟩,?_⟩
    · rw [ht]
      exact add_lt_of_neg_right _ (sub_neg.mpr hr.2)
    rw [ht]
    apply lower Z hd hx ha hr
    unfold roof
    linarith

  · have he : L p z j = L p z i + z i := ha _
    have ht : L p z j + (r-z i) = L p z i + r := by linarith
    have hy : L p z i + r < L p z j := by linarith
    refine ⟨⟨by rw [ht]; exact hr.1,?_⟩,?_⟩
    · unfold roof
      linarith only [ht,hy,Z.below j]
    rw [ht]
    exact upper Z hd hx ha hr hy
  · have he (v : Fin k → ℝ) : L p v i + v i = R p v o + v o :=
      (hi.total hp.1 (fun a ↦ (hp.2.2 a).1) v).trans
        (ho.total hp.2.1 (fun a ↦ (hp.2.2 a).2) v).symm
    have hf : L p z j = L p z o + z o := ha _
    have ht : L p z j + (r-z i) = roof p z o + (L p z i+r) := by
      unfold roof
      linarith only [he z,hf]
    have hy : roof p z o + (L p z i+r) < L p z j := by linarith
    refine ⟨⟨?_,?_⟩,?_⟩
    · rw [ht]
      exact add_nonneg (Z.pos _).le hr.1
    · unfold roof
      linarith only [h,Z.below j]
    rw [ht]
    exact wrap Z hd hx (he x) (ha x) hr hy

end Riding

end Defect

end PMix.Fixed
