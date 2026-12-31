module

public import PCoeff.RidingWrap
public import PCoeff.FogDetect

/-! # Symbolic horizontal steps at signed heights -/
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


def Here (p : Rows (Fin k)) (z : Fin k → ℝ) (i : Fin k) (r : ℝ) :=
  L p z i + r ∈ Ico 0 (roof p z i)

def Next (p : Rows (Fin k)) (z : Fin k → ℝ) (i j : Fin k) (r : ℝ) :=
  (0 ≤ r - z i ∧ After p.bottom i j) ∨
  (r - z i < 0 ∧ (After p.top i j ∨
      (Terminal p.top i ∧ ∃ o, Terminal p.bottom o ∧ After p.top o j)))

theorem next_exists (hp : p.Valid) (hs : 0 ≤ ∑ i, z i)
    (hz : ∀ i, 0 < height p z i) (hr : Here p z i r) :
    ∃ j, Next p z i j r := by
  have ht := fun m ↦ (hp.2.2 m).1
  have hb := fun m ↦ (hp.2.2 m).2
  obtain ⟨a,ha⟩ := terminal_of (ht i)
  obtain ⟨b,hb'⟩ := terminal_of (hb i)
  rcases le_or_gt 0 (r - z i) with h|h
  · have hn : i ≠ b := by
      rintro rfl
      have hh := hr.2
      unfold roof at hh
      have he : R p z i + z i = ∑ m, z m := hb'.total hp.2.1 hb z
      linarith
    obtain ⟨j,hj⟩ := hb'.next hp.2.1 hb hn
    exact ⟨j,.inl ⟨h,hj⟩⟩
  by_cases hn : i = a
  · subst a
    obtain ⟨j,hj⟩ := ha.next hp.1 ht (different hp hz ha hb').symm
    exact ⟨j,.inr ⟨h,.inr ⟨ha,b,hb',hj⟩⟩⟩
  obtain ⟨j,hj⟩ := ha.next hp.1 ht hn
  exact ⟨j,.inr ⟨h,.inl hj⟩⟩

end Riding

end Defect

end PMix.Fixed
