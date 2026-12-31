module

public import PCoeff.DellStep

/-! # Vertical flights between base points are exactly orbit segments -/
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


theorem rise (Z : Floor W p x z d P) (ha : a ∈ PMix.Rauzy.base x) (n : ℕ) :
    ∃ t, 0 ≤ t ∧ W.V.move t (P a 0) = P ((p.iet x)^[n] a) 0 := by
  induction n generalizing a with
  | zero => exact ⟨0,le_rfl,by rw [W.V.zero]; rfl⟩
  | succ n ih =>
    obtain ⟨t,ht,he⟩ := ih (Z.valid.iet_mapsTo Z.widths ha)
    obtain ⟨i,hi⟩ := Z.valid.top_cover ha
    have hu : a-L p x i ∈ Ico 0 (x i) := ⟨sub_nonneg.mpr hi.1,by linarith only [hi.2]⟩
    obtain ⟨o,v,hv,hv',_⟩ := Keel.step Z hu 0
    have h := Z.valid.iet_offset Z.widths i hu
    rw [add_sub_cancel,hv'] at h
    have hh := Wake.next Z hu hv' 0
    rw [add_sub_cancel,sub_zero,← h] at hh
    exact ⟨height p z i+t,add_nonneg (Z.high i).le ht,by
      rw [Function.iterate_succ_apply,W.V.add,hh,he]⟩

theorem drop (Z : Floor W p x z d P)
    (ha : a ∈ PMix.Rauzy.base x) (hb : b ∈ PMix.Rauzy.base x)
    (ht : 0 ≤ t) (he : W.V.move t (P a 0) = P b 0) :
    ∃ n : ℕ, (p.iet x)^[n] a = b := by
  obtain ⟨j,hj⟩ := Z.valid.top_cover hb
  have hv : b-L p x j ∈ Ico 0 (x j) := ⟨sub_nonneg.mpr hj.1,by linarith only [hj.2]⟩
  obtain ⟨m,_,hm⟩ := Finset.exists_min_image Finset.univ (height p z) ⟨j,Finset.mem_univ j⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (t/height p z m)
  have hn' := (div_lt_iff₀ (Z.high m)).mp hn
  clear hn
  induction n generalizing a t with
  | zero => simp at hn'; exact (ht.not_gt hn').elim
  | succ n ih =>
    obtain ⟨i,hi⟩ := Z.valid.top_cover ha
    have hu : a-L p x i ∈ Ico 0 (x i) := ⟨sub_nonneg.mpr hi.1,by linarith only [hi.2]⟩
    rcases lt_or_ge t (height p z i) with h|h
    · rw [Z.up,zero_add] at he
      have h₀ := Meter.coords Z hu hv ⟨ht,h⟩ ⟨le_rfl,Z.high _⟩
        (by rw [add_sub_cancel,add_sub_cancel]; exact he)
      refine ⟨0,?_⟩
      rw [Function.iterate_zero_apply]
      linarith only [h₀.2.1,congrArg (L p x) h₀.1]
    obtain ⟨o,v,hv',he',_⟩ := Keel.step Z hu 0
    have h₀ := Z.valid.iet_offset Z.widths i hu
    rw [add_sub_cancel,he'] at h₀
    have hh := Wake.next Z hu he' 0
    rw [add_sub_cancel,sub_zero,← h₀] at hh
    have hn : t-height p z i < n*height p z m := by
      push_cast at hn'
      linarith only [hn',hm i (Finset.mem_univ i)]
    obtain ⟨r,hr⟩ := ih (Z.valid.iet_mapsTo Z.widths ha) (sub_nonneg.mpr h)
      (by rw [← hh,← W.V.add,add_sub_cancel,he]) hn
    exact ⟨r+1,by rw [Function.iterate_succ_apply,hr]⟩

end Dell
end Riding
end Defect
end PMix.Fixed
