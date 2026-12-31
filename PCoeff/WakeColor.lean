module

public import PCoeff.WakeTrace

/-! # Horizontal comparison along one floor and its endpoint certificates -/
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


namespace Wake
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [MeasurableEq X] [IsFiniteMeasure μ]


def color (W : Axes μ) (P : ℝ → ℝ → X) (p : Rows (Fin k)) (x : Fin k → ℝ)
    (i : Fin k) (y t u : ℝ) :=
  W.H.move (-u) (W.V.move t (P (L p x i+u) y))

theorem color_eq :
    color W P p x i y t u = color W P p x i y t v ↔
    W.H.move (v-u) (W.V.move t (P (L p x i+u) y)) = W.V.move t (P (L p x i+v) y) := by
  refine ((W.H.move v).injective.eq_iff).symm.trans ?_
  unfold color
  rw [← W.H.add,← W.H.add,neg_add_cancel,W.H.zero,neg_add_eq_sub]

theorem mark (Z : Floor W p x z d P) (hu : u ∈ Ico 0 (x i)) (hv : v ∈ Ico 0 (x i))
    (hy : y ∈ Ico 0 (height p z i)) (ht : 0 ≤ t)
    (hc : color W P p x i y t u ≠ color W P p x i y t v) :
    Mark W P p x i y t (min u v) (max u v) := by
  obtain ⟨o,_,ho⟩ := Finset.exists_min_image Finset.univ (height p z) ⟨i,Finset.mem_univ i⟩
  obtain ⟨n,hn⟩ := exists_nat_gt ((y+t)/height p z o)
  have hn' := (div_lt_iff₀ (Z.high o)).mp hn
  rcases le_total u v with h|h
  · rw [min_eq_left h,max_eq_right h]
    exact (trace Z (fun j ↦ ho j (Finset.mem_univ j)) hu hv h hy ht hn').resolve_left
      (fun e ↦ hc (color_eq.mpr e))
  rw [min_eq_right h,max_eq_left h]
  exact (trace Z (fun j ↦ ho j (Finset.mem_univ j)) hv hu h hy ht hn').resolve_left
    (fun e ↦ hc (color_eq.mpr e).symm)

end Wake
end Riding
end Defect
end PMix.Fixed
