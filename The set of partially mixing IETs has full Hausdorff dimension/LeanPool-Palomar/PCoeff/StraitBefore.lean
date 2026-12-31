module

public import PCoeff.StraitPending
public import PCoeff.StraitTally

/-! # Bounding a first count by intervening exceptional visits -/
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


theorem count_before (Z : Floor W p x z d P) (hd : Cut p x l G S)
    (hf : Facing β (L p x l) (R p x l)) (hu : u ∈ Ico 0 (x i))
    (hb : ∀ i v, Place P p x z (P b 0) i v → i ≠ l)
    (he : (p.iet x)^[n₀] (L p x i+u) = b)
    (ha : ∀ m < n₀, (p.iet x)^[m] (L p x i+u) ∉ p.iet x ⁻¹' I) :
    ∃ r c, 0 ≤ r ∧ W.V.move r (P (L p x i+u) 0) = P b 0 ∧
      Ledger P p x z l β (P (L p x i+u) 0) (P b 0) c ∧
      c + waiting p x l i u ≤ tally (p.iet x) I (strip p x l \ I) n₀ (L p x i+u) := by
  induction n₀ generalizing i u with
  | zero =>
    rw [Function.iterate_zero_apply] at he
    subst b
    have hi := hb _ _ (Ferry.base Z hu)
    exact ⟨0,0,le_rfl,by rw [W.V.zero],⟨i,i,u,u,Ferry.base Z hu,Ferry.base Z hu,
      by rw [sub_self]; exact Count.zero⟩,by simp [waiting,hi,tally]⟩
  | succ n ih =>
    obtain ⟨j,v,hv,he',ht⟩ := Keel.step Z hu 0
    have hj : p.iet x (L p x i+u) = L p x j+v := (Z.valid.iet_offset Z.widths i hu).trans he'
    rw [Function.iterate_succ_apply,hj] at he
    obtain ⟨r,c,hr,hr',hc,hc'⟩ := ih hv he (fun m hm ↦ by
      simpa only [Function.iterate_succ_apply,hj] using ha (m+1) (by omega))
    have h₀ : L p x j+v ∉ I := by rw [← hj]; exact ha 0 (by omega)
    have hh : |p.jump x l| ≤ x l := by linarith only [hd.broad,abs_nonneg (p.jump x l)]
    have h₁ : Ledger P p x z l β (P (L p x i+u) 0) (P (L p x j+v) 0) (enter l i j) :=
      ⟨i,j,u,v,Ferry.base Z hu,Ferry.base Z hv,crossing Z.valid Z.widths hh hf hu hv he'⟩
    refine ⟨height p z i + r,enter l i j+c,add_nonneg (Z.high _).le hr,?_,h₁.join Z hc,?_⟩
    · rw [sub_zero] at ht
      rw [W.V.add,ht,hr']
    simp only [tally,hj,indicator_of_mem (show L p x j+v ∈ Iᶜ from h₀)]
    linarith only [pending hd hu hv he' h₀,hc']

end Strait
end Riding
end Defect
end PMix.Fixed
