module

public import PCoeff.BarrierFirst

/-! # An open meeting has a nonnegative first jump -/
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


theorem first_jump (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (hf : follows p x (n::V) a b) (hb : b ∈ piece p.top x j)
    (he : vector U = profile p i j (n::V)) (hj : j ∈ U) :
    0 ≤ p.jump x n := by
  obtain ⟨h,hh,hm⟩ := least_label x j (n::V) p
  have hm' (l) (hl : l ∈ n::V) : L p x h ≤ L p x l := hm l (List.mem_cons_of_mem _ hl)
  have ho (l) (hl : L p x l ≤ L p x h) : R p (vector (n::V)) l ≤ 0 := by
    apply le_trans (prefix_nonneg hp hx he hj (hl.trans (hm j List.mem_cons_self)))
    exact (blank_prefix hp.1 (fun t ↦ (hp.2.2 t).1) hx
      (fun t ht ↦ hl.trans (hm' t ht))).le
  have ha := no_entrance hp hx (h:=h) (fun l hl hne ↦ by
    have hr := over hp hx hl ho (hm' l hl)
    rwa [ite_eq_right hne] at hr) hf hb hh
  obtain rfl := piece_unique hx ha hf.1 (hp.2.2 h).1 (hp.2.2 n).1
  have hr := over hp hx (show h ∈ h::V from List.mem_cons_self) ho le_rfl
  rw [ite_eq_left rfl,add_zero] at hr
  exact sub_nonneg.mpr hr

end Barrier

end Riding

end Defect

end PMix.Fixed
