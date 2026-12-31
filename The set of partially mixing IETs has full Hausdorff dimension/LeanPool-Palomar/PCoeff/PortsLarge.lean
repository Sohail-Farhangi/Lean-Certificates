module

public import PCoeff.PortsSole

/-! # One bottom label accounts for the displacement up to a controlled error -/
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

theorem Deal.small_sum {S : Finset (Fin k)}
    (h : ∀ j ∈ S, alpha p x i j * L p z i ≤ 2*ε) :
    (∑ j ∈ S, alpha p x i j) * L p z i ≤ 2*k*ε := by
  rw [Finset.sum_mul]
  apply (Finset.sum_le_sum h).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  have hc : (S.card : ℝ) ≤ k := by exact_mod_cast (show S.card ≤ k by simpa using Finset.card_le_univ S)
  have ht := mul_le_mul_of_nonneg_right hc T.positive
  linarith only [ht]

theorem Deal.large (hf : Solitary p) (h : 2*k*ε < spanLen C x * L p z i) :
    ∃ j ∈ C, heavy p x z i j ε ∧ (spanLen C x - alpha p x i j) * L p z i ≤ 2*k*ε := by
  let S := Finset.univ.erase i
  have ht : ∑ j ∈ S, alpha p x i j = spanLen C x := alpha_fringe T.last T.pos T.wide
  have he : ∃ j ∈ S, 2*ε < alpha p x i j * L p z i := by
    by_contra! hn
    have hs := T.small_sum hn
    rw [ht] at hs
    exact h.not_ge hs
  obtain ⟨j,hj,hh⟩ := he
  have hg : heavy p x z i j ε := ⟨(Finset.mem_erase.mp hj).1,hh⟩
  refine ⟨j,T.focus hf hg.1 (by linarith only [hh,T.positive]),hg,?_⟩
  have hi (l) (hl : l ∈ S.erase j) : alpha p x i l * L p z i ≤ 2*ε := by
    obtain ⟨hne,hl⟩ := Finset.mem_erase.mp hl
    exact le_of_not_gt fun hb ↦ hne (T.sole hf ⟨(Finset.mem_erase.mp hl).1,hb⟩ hg)
  have hb := T.small_sum hi
  rw [Finset.sum_erase_eq_sub hj,ht] at hb
  exact hb

end Ports

end Riding

end Defect

end PMix.Fixed
