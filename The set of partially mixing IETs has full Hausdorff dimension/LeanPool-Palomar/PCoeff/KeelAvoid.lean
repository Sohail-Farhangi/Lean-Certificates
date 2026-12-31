module

public import PCoeff.KeelHorizontal
public import PCoeff.BeamArrival

/-! # Avoidance of a given open-top column along a vertical segment -/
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


namespace Keel
variable {l : Fin k} {N : ℕ}


def Avoid (W : Axes μ) (P : ℝ → ℝ → X) (p : Rows (Fin k)) (x z : Fin k → ℝ)
    (l : Fin k) (t : ℝ) (q : X) : Prop :=
  ∀ a ∈ Ico 0 (x l), ∀ b ∈ Ico 0 (height p z l), ∀ c ∈ Icc 0 t,
    W.V.move c q ≠ P (L p x l+a) b

omit [MeasurableEq X] [IsFiniteMeasure μ]

theorem Avoid.shift (h : Avoid W P p x z l t q) (hr : 0 ≤ r) (hb : r+b ≤ t) :
    Avoid W P p x z l b (W.V.move r q) := by
  intro a ha y hy c hc
  rw [← W.V.add]
  exact h a ha y hy _ ⟨add_nonneg hr hc.1,(add_le_add_right hc.2 r).trans hb⟩

theorem Avoid.other (ht : 0 ≤ t) (hu : u ∈ Ico 0 (x i))
    (hy : y ∈ Ico 0 (height p z i))
    (h : Avoid W P p x z l t (P (L p x i+u) y)) : i ≠ l := by
  rintro rfl
  exact h u hu y hy 0 ⟨le_rfl,ht⟩ (by rw [W.V.zero])

theorem avoid_of_late (ht : t ≤ N*height p z l)
    (ha : q ∉ Beam.arrives W P p x z l N) : Avoid W P p x z l t q :=
  fun a h b g c e he ↦ ha ⟨a,h,b,g,c,⟨e.1,e.2.trans ht⟩,he⟩

theorem step (Z : Floor W p x z d P) (hu : u ∈ Ico 0 (x i)) (y : ℝ) :
    ∃ j v, v ∈ Ico 0 (x j) ∧ R p x i+u = L p x j+v ∧
      W.V.move (height p z i-y) (P (L p x i+u) y) = P (L p x j+v) 0 := by
  have hh := Z.valid.iet_mem Z.widths (cell_piece (p:=p) hu)
  rw [Z.valid.iet_offset Z.widths i hu] at hh
  obtain ⟨j,hj⟩ := Z.valid.top_cover hh
  change R p x i+u ∈ Ico (L p x j) (L p x j + x j) at hj
  refine ⟨j,R p x i+u-L p x j,
    ⟨sub_nonneg.mpr hj.1,by linarith only [hj.2]⟩,by rw [add_sub_cancel],?_⟩
  rw [Z.up,add_sub_cancel,add_sub_cancel,height_roof,← Z.over i _ hu,add_zero]

end Keel
end Riding
end Defect
end PMix.Fixed
