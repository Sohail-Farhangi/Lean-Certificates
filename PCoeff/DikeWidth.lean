module

public import PCoeff.DikeDuo

/-! # An upper bound for the escape width from two nearly coincident pairs -/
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
variable {m : Fin k} {g e : ℝ}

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


namespace Dike
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [MeasurableEq X] [IsFiniteMeasure μ]

open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}

open PathCost Traverse.Region
variable {n₀ m₀ : ℕ} {c₀ r₁ r₂ : ℝ}

open Meter

open Patrol Matrix
variable {J : List (Arrow (Fin k))}

open Glen

variable {q₁ q₂ q₃ q₄ : X} {γ : Bool} {d₀ : ℝ}

variable {j₁ j₂ : ℤ} {s₂ t₁ t₂ : ℝ}

open Traverse.Bank Chime

open Prism.Hinge.Strand.Gate.Bay
variable {a₁ a₂ δ : ℝ} {j₃ j₄ : ℤ}

open Ferry
variable {a₃ a₄ : ℝ} {n₁ n₂ n₃ : ℕ}

variable {S D I B₀ : Set ℝ} {L₀ : List (Fin k)}

variable {T Y : ℝ → ℝ}

open Firth
variable {E : Set ℝ} {s₃ c₃ a₅ : ℝ}

open Strait Alto Prism.Shape Return Thread Mosaic
variable {r₁ : Rows (Fin k)} {M₃ : List (Arrow (Fin k))}

open Ria Fjord

open Weir
variable {ε : ℝ}

open Dell Dune

open Fennel
variable {A₀ B₁ C₁ : Set ℝ}


theorem small (hA : MeasurableSet A₀) (ha : volume.real A₀ = a)
    (hB : MeasurableSet B₁) (hC : volume C₁ ≠ ∞)
    (h₁ : A₀ ⊆ C₁) (h₂ : B₁ ⊆ C₁) (hc : volume.real C₁ ≤ a+b) :
    volume.real (B₁ \ A₀) ≤ b := by
  have hd : Disjoint A₀ (B₁ \ A₀) := disjoint_left.mpr fun _ h h' ↦ h'.2 h
  have hh : volume.real (A₀ ∪ (B₁ \ A₀)) ≤ a+b := (measureReal_mono (union_subset h₁ (sdiff_subset.trans h₂)) hC).trans hc
  rw [measureReal_union hd (hB.inter hA.compl) (measure_ne_top_of_subset h₁ hC)
    (measure_ne_top_of_subset (sdiff_subset.trans h₂) hC),ha] at hh
  exact (add_le_add_iff_left a).mp hh

def Close (p : Rows (Fin k)) (x : Fin k → ℝ) (l m : Fin k) (ε : ℝ) :=
  ∀ i, i = l ∨ i = m →
    (∑ j, x j) ≤ L p x i + (x l+x m+ε) ∧
    (∑ j, x j) ≤ R p x i + (x l+x m+ε)

theorem Close.width (h : Close p x l m ε)
    (hp : p.Valid) (hx : ∀ i, 0 < x i) (hn : l ≠ m) (he : 0 ≤ ε) :
    volume.real (duo p.bottom x l m \ duo p.top x l m) ≤ ε := by
  let y := ∑ j, x j
  let C := Ico (y-(x l+x m+ε)) y
  have ht : volume.real C ≤ x l+x m+ε := by
    unfold C
    rw [Real.volume_real_Ico,sub_sub_cancel,
      max_eq_left (show 0 ≤ x l+x m+ε from add_nonneg (add_nonneg (hx _).le (hx _).le) he)]
  apply small (duo_meas ..) (size hp hx hn) (duo_meas ..) measure_Ico_lt_top.ne _ _ ht
  · intro a ha
    have hh (i) (hi : i = l ∨ i = m) (ha : a ∈ piece p.top x i) : a ∈ C :=
      ⟨(sub_le_iff_le_add.mpr (h i hi).1).trans ha.1,
        (piece_subset_base hp.1 (fun o ↦ (hp.2.2 o).1) hx i ha).2⟩
    exact ha.elim (hh _ (Or.inl rfl)) (hh _ (Or.inr rfl))
  intro a ha
  have hh (i) (hi : i = l ∨ i = m) (ha : a ∈ piece p.bottom x i) : a ∈ C :=
    ⟨(sub_le_iff_le_add.mpr (h i hi).2).trans ha.1,
      (piece_subset_base hp.2.1 (fun o ↦ (hp.2.2 o).2) hx i ha).2⟩
  exact ha.elim (hh _ (Or.inl rfl)) (hh _ (Or.inr rfl))

end Dike
end Riding
end Defect
end PMix.Fixed
