module

public import PCoeff.FirthStep

/-! # An arbitrary positive flight in the restricted coordinates -/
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


namespace Firth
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


theorem Cut.trace (hd : Cut p x l G S) (hI : volume I ≠ ∞)
    (hC : ∀ t ∉ I, t ∈ G ↔ t ∈ S)
    (Z : Floor W p x z d P) (hx : Independent x)
    (hg : |p.jump x l| ≤ x l) (hf : Facing β (L p x l) (R p x l))
    (hK : ∀ j, M ≤ height p z j)
    (hu : u ∈ Ico 0 (x i))
    (hy : y ∈ Ico 0 (height p z i)) (ht : 0 ≤ t) (hn : y+t < N*M)
    (hw : w₁ ∈ Ico 0 (x j)) (hb : b ∈ Ico 0 (height p z j))
    (he : W.V.move t (P (L p x i+u) y) = P (L p x j+w₁) b)
    (hc : Count x l β i j (w₁-u) c) :
    ∃ U, p.jump x ⬝ᵥ vector U = L p x j+w₁-(L p x i+u) ∧
      |lengthTo G (L p x j+w₁)-lengthTo G (L p x i+u)-p.jump (sizes p x G) ⬝ᵥ vector U| ≤
        (c+waiting p x l i u-waiting p x l j w₁)*volume.real (I \ G) := by
  induction N generalizing t i u y c with
  | zero => simp at hn; exact (hn.not_ge (add_nonneg hy.1 ht)).elim
  | succ N ih =>
    rcases lt_or_ge (y+t) (height p z i) with h|h
    · rw [Z.up] at he
      obtain ⟨rfl,rfl,rfl⟩ := Meter.coords Z hu hw ⟨add_nonneg hy.1 ht,h⟩ hb he
      have h₀ : Count x l β i i (u-u) 0 := by rw [sub_self]; exact Count.zero
      rw [Count.unique hx hc h₀]
      exact ⟨[],by simp [vector,PMix.Rauzy.visits,dotProduct],
        by simp [vector,PMix.Rauzy.visits,dotProduct]⟩
    obtain ⟨o,a,ha,hea,_⟩ := Keel.step Z hu y
    have hn' : 0+(y+t-height p z i) < N*M := by
      push_cast at hn
      linarith only [hn,hK i]
    have he' : W.V.move (y+t-height p z i) (P (L p x o+a) 0) = P (L p x j+w₁) b := by
      rw [← Wake.next Z hu hea y,← W.V.add,show height p z i-y+(y+t-height p z i) = t by ring,he]
    have hz : (0:ℝ) ∈ Ico 0 (height p z o) := ⟨le_rfl,Z.high o⟩
    obtain ⟨c',hc₀,hc₁,_⟩ := Meter.clocked Z hg hf ha hz hw hb (sub_nonneg.mpr h) he'
    have h₀ := (crossing Z.valid Z.widths hg hf hu ha hea).join hc₁
    rw [show a-u+(w₁-a) = w₁-u by ring] at h₀
    rw [Count.unique hx hc h₀]
    obtain ⟨U,hU,h₁⟩ := ih ha hz (sub_nonneg.mpr h) hn' he' hc₁
    refine ⟨i::U,?_,?_⟩
    · rw [cons_vector,vector_one,dotProduct_add,dotProduct_single,mul_one,hU]
      unfold L R at hea
      unfold Rows.jump L
      linarith only [hea]
    rw [cons_vector,vector_one,dotProduct_add,dotProduct_single,mul_one]
    have h₂ := hd.step hI hC hu ha hea
    rw [abs_le] at h₁ h₂ ⊢
    constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

end Firth
end Riding
end Defect
end PMix.Fixed
