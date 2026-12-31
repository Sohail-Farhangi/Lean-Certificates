module

public import PCoeff.BarrierOver

/-! # The first visit to the least label is the initial point -/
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

namespace Barrier
open Prism.Shape
variable {l h : Fin k}


theorem least_label (x : Fin k → ℝ) (j : Fin k) (V : List (Fin k)) (p : Rows (Fin k)) :
    ∃ h ∈ j::V, ∀ a ∈ j::V, L p x h ≤ L p x a := by
  obtain ⟨h,hh,h'⟩ := Finset.exists_min_image (j::V).toFinset (L p x)
    ⟨j,List.mem_toFinset.mpr List.mem_cons_self⟩
  exact ⟨h,List.mem_toFinset.mp hh,fun a ha ↦ h' _ (List.mem_toFinset.mpr ha)⟩

theorem no_entrance (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (ht : ∀ n ∈ V, h ≠ n → L p x h + x h ≤ R p x n)
    (hf : follows p x V a b) (hb : b ∈ piece p.top x j) (hh : h ∈ j::V) :
    a ∈ piece p.top x h := by
  induction V generalizing a with
  | nil =>
    have he : h = j := by simpa using hh
    change a = b at hf
    rwa [he,hf]
  | cons n V ih =>
    by_cases he : h = n
    · rw [he]; exact hf.1
    have h' : h ∈ j::V := by simpa [he] using hh
    have hm := ih (fun l hl ↦ ht l (List.mem_cons_of_mem _ hl)) hf.2 h'
    have hn : p.iet x a ∈ piece p.bottom x n := arrives hp hx hf.1
    exact (hm.2.not_ge ((ht n List.mem_cons_self he).trans hn.1)).elim

end Barrier

end Riding

end Defect

end PMix.Fixed
