module

public import PCoeff.StraitApproach
public import PCoeff.StraitEncounter

/-! # Excluding separated broad columns of sufficient area, with no time bound -/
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


theorem Setting.impossible [StandardBorelSpace X] [IsProbabilityMeasure μ]
    (H₁ : Setting Z J r₀ a₀ l j β γ s N M₁)
    (Z₁ : Floor W r₀ a₀ (undo J z) d₀ P) (hd : 0 < d) (hd' : 0 < d₀)
    (hA : Calibrated Z hm K) (hB : Calibrated Z₁ hm K) (hk : 0 < K)
    (hr : Alto.Ready p x z f s e K l) (hs : x ⬝ᵥ height p f = s)
    (hr' : Alto.Ready r₀ a₀ (undo J z) z₀ s e K j) (hs' : a₀ ⬝ᵥ height r₀ z₀ = s)
    (ht : 0 < t) (hE : error W s t ≤ e) (hu : e ≤ 1/40)
    (hh : 7680*K*N*e ≤ x l*height p z l)
    (hh' : 7680*K*N*e ≤ a₀ j*height r₀ (undo J z) j) : False := by
  obtain ⟨E,_,he,h₁⟩ := approach Z hd hA hk hr hs ht hE hu H₁.room hh
  obtain ⟨F,hF,hf,h₂⟩ := approach Z₁ hd' hB hk hr' hs' ht hE hu H₁.room' hh'
  obtain ⟨q,⟨a,ha,u,hu',ha'⟩,b,hb,v,hv,hb'⟩ :=
    encounter W (40*t) he hf hF h₁ h₂
  have ht' : 0 ≤ 40*t+b-a := by linarith only [ha.2,hb.1]
  have ht'' : W.V.move (40*t+b-a) (P (L p x l+u) 0) = P (L r₀ a₀ j+v) 0 := by
    rw [← ha',← W.V.add,show a+(40*t+b-a) = 40*t+b by ring,W.V.add,hb']
  obtain ⟨c₁,c₂,_,hc,h⟩ := Ferry.link Z H₁.walk H₁.widths Z₁ H₁.avoid
    (by linarith only [H₁.broad,H₁.pos]) H₁.side (by linarith only [H₁.broad',H₁.pos'])
    H₁.side' (Ferry.base Z (situated H₁.broad hu'.1)) (Ferry.base Z₁ (situated H₁.broad' hv.1))
    ht' ht''
  have he₀ : 0 ≤ e := (show 0 ≤ error W s t from measureReal_nonneg).trans hE
  have h₀ : 64*K*N*e ≤ 7680*K*N*e := by gcongr; norm_num
  exact H₁.barrier Z₁ hu' hv h (zero_lt_one.trans_le hc) hA hB hk.le hE
    (h₀.trans hh) (h₀.trans hh')

end Strait
end Riding
end Defect
end PMix.Fixed
