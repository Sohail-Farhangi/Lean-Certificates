module

public import PCoeff.JetTraced
public import PCoeff.JetLimit

/-! # Endpoint cut before the first return of the right-hand trace -/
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


namespace Jet
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [MeasurableEq X] [IsFiniteMeasure μ]

open Wake
variable {w₁ w₂ ρ θ : ℝ}


theorem mark (Z : Floor W p x z d P) (hu : u ∈ Ico 0 (x i))
    (hv : v ∈ Ico 0 (x i)) (hy : y ∈ Ico 0 (height p z i)) (ht : 0 ≤ t)
    (hc : color W P p x i y t u ≠ color W P p x i y t v)
    (hC : Clear W P p x i y t τ (max u v))
    (hρ : |v-u| ≤ ρ) :
    ∃ c ∈ Ioc (min u v) (max u v), ∃ l, Seen W P p x i y t τ ρ c l := by
  obtain ⟨o,_,ho⟩ := Finset.exists_min_image Finset.univ (height p z) ⟨i,Finset.mem_univ i⟩
  obtain ⟨n,hn⟩ := exists_nat_gt ((y+t)/height p z o)
  have hn' := (div_lt_iff₀ (Z.high o)).mp hn
  have h : Hit W P p x i y t (min u v) (max u v) := by
    rcases le_total u v with he|he
    · rw [min_eq_left he,max_eq_right he]
      exact (traced Z (fun j ↦ ho j (Finset.mem_univ j)) hu hv he hy ht hn').resolve_left
        (fun e ↦ hc (color_eq.mpr e))
    rw [min_eq_right he,max_eq_left he]
    exact (traced Z (fun j ↦ ho j (Finset.mem_univ j)) hv hu he hy ht hn').resolve_left
      (fun e ↦ hc (color_eq.mpr e).symm)
  obtain ⟨c,hc',r,hr,l,hl,hr'⟩ := h
  refine ⟨c,hc',l,r,hr,hl,_,?_,hr',hC⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hc'.2)]
  have hh := hc'.1
  rw [min_lt_iff] at hh
  rcases le_total u v with he|he
  · rw [max_eq_right he]
    rcases hh with h|h <;> linarith only [h,hρ,le_abs_self (v-u),abs_nonneg (v-u)]
  rw [max_eq_left he]
  rcases hh with h|h <;> linarith only [h,hρ,le_abs_self (v-u),neg_le_abs (v-u),abs_nonneg (v-u)]

end Jet
end Riding
end Defect
end PMix.Fixed
