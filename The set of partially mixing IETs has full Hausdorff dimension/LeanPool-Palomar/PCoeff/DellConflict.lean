module

public import PCoeff.DellCharge
public import PCoeff.DellBill
public import PCoeff.DellBefore

/-! # Integrating the lower bound, even when the switching set may be null -/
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


namespace Dell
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


theorem conflict (h : Sieve p x l I G S) (hI : MeasurableSet I)
    (hm : 16*volume.real (Dell.rim p x l \ I) < d)
    (hh : (I \ G).Nonempty)
    (hv : ∀ a ∈ I \ G, ∃ n, d ≤ 16*(Strait.tally (p.iet x) I (Dell.rim p x l \ I) n a*flux I G)) :
    False := by
  have hd : 0 < d := (mul_nonneg (by norm_num) measureReal_nonneg).trans_lt hm
  have hp : 0 < flux I G := by
    obtain ⟨a,ha⟩ := hh
    obtain ⟨n,hn⟩ := hv _ ha
    by_contra! h₀
    rw [le_antisymm h₀ (flux_nn _ _),mul_zero,mul_zero] at hn
    exact hd.not_ge hn
  have hc := Dell.charge (c:=d/16/flux I G) h hI (by
    intro a ha
    obtain ⟨n,hn⟩ := hv _ ha
    exact ⟨n,(div_le_iff₀ hp).mpr (by linarith only [hn])⟩)
  rw [div_mul_cancel₀ _ hp.ne'] at hc
  linarith only [hc,hm]

theorem lost_exists (h : ∃ a ∈ I, ∃ n : ℕ, T^[n] a ∈ D) :
    (I \ Firth.keep T Y I D).Nonempty := by
  rw [Firth.lost]
  obtain ⟨a,ha,n,hn⟩ := h
  induction n using Nat.strong_induction_on generalizing a with
  | h n ih =>
    by_cases hh : ∀ m < n, T^[m] a ∉ T ⁻¹' I
    · exact ⟨a,ha,n,hn,hh⟩
    push Not at hh
    obtain ⟨m,hm,hI⟩ := hh
    have hm' : T^[m+1] a ∈ I := by rw [Function.iterate_succ_apply']; exact hI
    apply ih (n-(m+1)) (by omega) _ hm'
    rw [← Function.iterate_add_apply,Nat.sub_add_cancel (show m+1 ≤ n by omega)]
    exact hn

end Dell
end Riding
end Defect
end PMix.Fixed
