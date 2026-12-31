module

public import PCoeff.FerryTrapped

/-! # Separation by finitely many marks bounds the number of displacements -/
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


namespace Fjord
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


variable {ι : Type*} [Fintype ι]

theorem separation (H : ι → ℝ → Prop) (h₁ : ∀ i a b, H i a → H i b → a = b)
    (R : ℝ → ℝ → Prop) (h₂ : ∀ a ∈ F, ∃ b, R a b)
    (h₃ : ∀ a b u v, R a u → R b v → a ≠ b → u ≤ v → ∃ i w, H i w ∧ w ∈ Ioc u v) :
    limited F (Fintype.card ι+1) := by
  classical
  rintro ⟨f,hf,hf'⟩
  choose u hu using fun i ↦ h₂ (f i) (hf' i)
  let B (x : ℝ) := Finset.univ.filter (fun i ↦ ∃ y, H i y ∧ y ≤ x)
  let g (i : Fin (Fintype.card ι+1+1)) : Fin (Fintype.card ι+1) :=
    ⟨(B (u i)).card,Nat.lt_succ_of_le (Finset.card_le_univ _)⟩
  have ha (i j) (hij : i ≠ j) (hle : u i ≤ u j) : g i < g j := by
    change (B (u i)).card < (B (u j)).card
    apply Finset.card_lt_card
    obtain ⟨m,w,hm,hw⟩ := h₃ _ _ _ _ (hu i) (hu j) (hf.ne hij) hle
    refine ⟨?_,?_⟩
    · intro o ho
      obtain ⟨y,hy,hy'⟩ := (Finset.mem_filter.mp ho).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,y,hy,hy'.trans hle⟩
    intro he
    have h : m ∈ B (u i) := he (Finset.mem_filter.mpr ⟨Finset.mem_univ _,w,hm,hw.2⟩)
    obtain ⟨y,hy,hy'⟩ := (Finset.mem_filter.mp h).2
    rw [h₁ _ _ _ hy hm] at hy'
    exact hw.1.not_ge hy'
  have h : Function.Injective g := by
    intro i j he
    by_contra hn
    rcases le_total (u i) (u j) with h|h
    · exact (ha i j hn h).ne he
    exact (ha j i (Ne.symm hn) h).ne he.symm
  have he := Fintype.card_le_of_injective g h
  simp only [Fintype.card_fin] at he
  omega

end Fjord
end Riding
end Defect
end PMix.Fixed
