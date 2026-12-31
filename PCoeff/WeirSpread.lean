module

public import PCoeff.WeirProject
public import PCoeff.WeirForward
public import PCoeff.WeirLimit

/-! # Spacing gives many projected flights in one displacement class -/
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


namespace Weir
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


theorem spread
    (Z : Floor W p x z d P) (h : Walk p J r₀) (hw : Widths J x a₀)
    (Z₁ : Floor W r₀ a₀ (undo J z) d₀ P)
    (hg : 4*|p.jump x l| ≤ x l) (hs : 4*(N*|s|) ≤ x l)
    (hu : u ∈ clear W P p x l s t N) (hv : secure W P r₀ a₀ j s t N v)
    (hv' : room (a₀ j) (2*(N*|s|)) v)
    (hc : BeamAt W P p x z l β r₀ a₀ j u v r 0) (hr : 0 ≤ r)
    (hh : 0 ≤ s*p.jump x l) (hg₁ : 0 < |p.jump x l|)
    (hd : |p.jump x l| ≤ M₁*|s|) (h₀ : |p.jump x l| ≤ N*|s|) (hn : M₂*M₁ ≤ N) :
    ¬ limited {δ | ∃ w, possibleAt W P p x z l β r₀ a₀ j (v-u) δ w} M₂ := by
  let shift (i : Fin (M₂+1)) : ℝ := ↑(i.val*M₁:ℕ)*s
  choose a ha n he using fun i ↦ Chime.wrap hg₁ (x l/4) (shift i) u
  intro hlim
  refine hlim ⟨fun i ↦ (v+shift i)-a i,?_,?_⟩
  · intro i o hio
    have he' : shift i-shift o = a i-a o := by linarith only [hio]
    have hlt : |shift i-shift o| < |p.jump x l| := by
      rw [he',abs_lt]
      constructor <;> linarith only [(ha i).1,(ha i).2,(ha o).1,(ha o).2]
    apply Fin.ext
    rcases lt_trichotomy i.val o.val with h₁|h₁|h₁
    · exact (hlt.not_ge (spacing hd h₁)).elim
    · exact h₁
    rw [abs_sub_comm] at hlt
    exact (hlt.not_ge (spacing hd h₁)).elim
  intro i
  have hi : i.val*M₁ ≤ N := (Nat.mul_le_mul_right M₁ (Nat.le_of_lt_succ i.isLt)).trans hn
  have ha' : a i ∈ lane p x l := ha i
  have h₁ := project Z h hw Z₁ hg hs hu hv hc hi ha' (he i)
  have h₂ : 0 ≤ shift i*p.jump x l := by
    unfold shift
    rw [mul_assoc]
    exact mul_nonneg (by positivity) hh
  have h₃ := forward_shift hu.1 ha' (he i) h₂
  refine ⟨a i,ha',v+shift i,hv'.shift ?_,rfl,⟨-n i,?_⟩,_,?_,h₁⟩
  · unfold shift
    rw [abs_mul,Nat.abs_cast]
    linarith only [h₀,mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) (abs_nonneg s)]
  · rw [Int.cast_neg,neg_mul]
    linarith only [he i]
  exact add_nonneg (neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg h₃ (Z.high _).le)) hr

end Weir
end Riding
end Defect
end PMix.Fixed
