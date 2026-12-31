module

public import PCoeff.StampInduce
public import PCoeff.StampTravel

/-! # Cutting and translating a rectangular chart -/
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

namespace Stamp

open Prism.Hinge.Strand Prism.Hinge.Thread
variable {l : List (Arrow (Fin k))} {p₁ : Rows (Fin k)}

namespace Pane
variable {I J : Set (ℝ × ℝ)} {r₁ t₁ r₂ t₂ : ℝ}


def block (r t a b : ℝ) := Ico r (r+a) ×ˢ Ico t (t+b)

def extent (I : Set (ℝ × ℝ)) (r t a b : ℝ) := volume.real (block r t a b ∩ I)

theorem finite (r t a b : ℝ) : volume (block r t a b) ≠ ⊤ := by
  rw [block,Measure.volume_eq_prod,Measure.prod_prod]
  exact ENNReal.mul_ne_top (by simp) (by simp)

theorem measurable (r t a b : ℝ) : MeasurableSet (block r t a b) :=
  measurableSet_Ico.prod measurableSet_Ico

theorem equal (h : ∀ u ∈ Ico 0 a, ∀ y ∈ Ico 0 b,
    (r₁+u,t₁+y) ∈ I ↔ (r₂+u,t₂+y) ∈ J) :
    extent I r₁ t₁ a b = extent J r₂ t₂ a b := by
  have ht : (fun q : ℝ × ℝ ↦ q+(r₁,t₁)) ⁻¹' (block r₁ t₁ a b ∩ I) =
      (fun q : ℝ × ℝ ↦ q+(r₂,t₂)) ⁻¹' (block r₂ t₂ a b ∩ J) := by
    ext ⟨u,y⟩
    simp only [mem_preimage,Prod.mk_add_mk,mem_inter_iff,block,mem_prod,
      add_comm u,add_comm y]
    have ha (r : ℝ) : r+u ∈ Ico r (r+a) ↔ u ∈ Ico 0 a := by simp
    have hb (t : ℝ) : t+y ∈ Ico t (t+b) ↔ y ∈ Ico 0 b := by simp
    rw [ha,ha,hb,hb]
    exact and_congr_right fun he ↦ h _ he.1 _ he.2
  have : (volume : Measure (ℝ × ℝ)).IsAddRightInvariant :=
    inferInstanceAs (Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)).IsAddRightInvariant
  rw [extent,extent,measureReal_def,measureReal_def,
    ← measure_preimage_add_right volume (r₁,t₁) (block r₁ t₁ a b ∩ I),
    ← measure_preimage_add_right volume (r₂,t₂) (block r₂ t₂ a b ∩ J),ht]

end Pane

end Stamp

end Defect

end PMix.Fixed
