module

public import PCoeff.PrincipalChoice
public import PCoeff.PrincipalAggregate
public import PCoeff.PlumeProfile

/-! # Extracting the normalized coordinate plan from the principal pair -/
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

variable {δ : ℝ} {S : Finset (Fin k)}

namespace Principal
variable (T : Principal p x z i j B C ε)
include T

open Plume

theorem pick (hk : 3 ≤ k) (ho : (interior (cone p)).Nonempty) :
    ∃ Q : Plan k, Q.win = i ∧ Q.main = j ∧
      (∀ m ∈ Q.rare, x Q.pivot ≤ x m ∧ height p z i * x m ≤ slack k * ε) ∧
      x j * |gather Q.rare z| ≤ 6*ε ∧ x j * |gather Q.rest z| ≤ 10*ε := by
  obtain ⟨S,hS,hi,hj,hs,hc⟩ := T.choice hk ho
  obtain ⟨l,hl,he⟩ := Finset.exists_min_image S x hS
  let Q : Plan k := ⟨i,j,S,l,hl,T.ne,hi,hj⟩
  have hr : x j * |gather Q.rare z| ≤ 6*ε := by
    rw [gather_at]
    exact (mul_le_mul_of_nonneg_right T.close_width.1 (abs_nonneg _)).trans hc
  refine ⟨Q,rfl,rfl,fun m hm ↦ ⟨he m hm,hs m hm⟩,hr,?_⟩
  have hv : x j * |gather Q.outer z| ≤ 4*ε := by
    rw [gather_at]
    exact (mul_le_mul_of_nonneg_right T.close_width.1 (abs_nonneg _)).trans T.aggregate
  rw [gather_at,Q.merge,← gather_at,← gather_at]
  exact (mul_le_mul_of_nonneg_left (abs_sub ..) (T.pos _).le).trans (by linarith only [hr,hv])

end Principal

end Ports

end Riding

end Defect

end PMix.Fixed
