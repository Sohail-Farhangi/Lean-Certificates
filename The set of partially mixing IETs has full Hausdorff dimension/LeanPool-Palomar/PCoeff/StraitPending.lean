module

public import PCoeff.StraitLeaving

/-! # The pending credit persists until a counted visit -/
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


namespace Strait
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


theorem still (he : R p x l+u = L p x l+v) (hv : v ∉ lane p x l) :
    waiting p x l l u ≤ waiting p x l l v := by
  have he' : v = u+p.jump x l := by unfold R L at he; unfold Rows.jump; linarith only [he]
  simp only [lane,mem_Ico] at hv
  rcases le_or_gt 0 (p.jump x l) with h|h
  · simp only [waiting,h,ite_true,true_and,abs_of_nonneg h] at hv ⊢
    split_ifs <;> first | norm_num; done | grind
  simp only [waiting,h.not_ge,ite_false,true_and,abs_of_nonpos h.le] at hv ⊢
  split_ifs <;> first | norm_num; done | grind

theorem pending (hd : Cut p x l G S)
    (hu : u ∈ Ico 0 (x i)) (hv : v ∈ Ico 0 (x j)) (he : R p x i+u = L p x j+v)
    (ha : L p x j+v ∉ I) :
    enter l i j + waiting p x l i u ≤
      (strip p x l \ I).indicator (fun _ ↦ (1:ℝ)) (L p x j+v) + waiting p x l j v := by
  have h₀ := indicator_nonneg (s:=strip p x l \ I) (f:=fun _ ↦ (1:ℝ))
    (fun _ _ ↦ zero_le_one) (L p x j+v)
  by_cases hj : j = l
  · subst j
    by_cases hi : i = l
    · subst i
      simp only [enter,ne_eq,not_true_eq_false,false_and,ite_false,zero_add]
      by_cases h : v ∈ lane p x l
      · rw [indicator_of_mem (show L p x l+v ∈ strip p x l \ I from
          ⟨(hd.belongs hv).mpr ⟨rfl,h⟩,ha⟩)]
        exact (waiting_range ..).2.trans (le_add_of_nonneg_right (waiting_range ..).1)
      exact (still he h).trans (le_add_of_nonneg_left h₀)
    rw [arriving hd.valid hd.pos hd.broad hi hu hv he]
    simpa [enter,waiting,hi] using h₀
  have hh : waiting p x l i u = 0 := by
    by_cases hi : i = l
    · subst i
      exact leaving hd.valid hd.pos hd.broad hj hu hv he
    simp [waiting,hi]
  rw [hh]
  simpa [enter,waiting,hj] using h₀

end Strait
end Riding
end Defect
end PMix.Fixed
