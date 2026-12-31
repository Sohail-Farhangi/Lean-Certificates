module

public import PCoeff.FerryDisps
public import PCoeff.FerryNearby
public import PCoeff.ChimeWrap

/-! # Many displacements at a fixed pair of entry counts -/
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


namespace Ferry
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


theorem spread (Z : Floor W p x z d P) (h : Walk p J r₀) (hw : Widths J x a₀)
    (Z₁ : Floor W r₀ a₀ (undo J z) d₀ P) (hl : l ∉ itinerary J j)
    (hf : facing p l U) (hg : |p.jump x l| < a₀ j)
    (hg₁ : 4*|p.jump x l| ≤ x l) (hg₂ : 4*|r₀.jump a₀ j| ≤ a₀ j)
    (hs₁ : 4*(N*|s|) ≤ x l) (hs₂ : 4*(N*|s|) ≤ a₀ j)
    (ha : u ∈ lane p x l) (hb : v ∈ lane r₀ a₀ j)
    (hu : u ∉ Gust.lanes W P p x l s t (x l/4) N)
    (hv : v ∉ Gust.lanes W P r₀ a₀ j s t (a₀ j/4) N)
    (hc : Link W P p x z l β r₀ a₀ (undo J z) j γ
      (P (L p x l+u) 0) (P (L r₀ a₀ j+v) 0) r c₁ c₂)
    (hg₁' : 0 < |p.jump x l|) (hg₂' : 0 < |r₀.jump a₀ j|)
    (hfree : Bower.FreePair |p.jump x l| |r₀.jump a₀ j|)
    (hd : |p.jump x l| ≤ M₁*|s|) (hn : M₂*M₁ ≤ N) :
    ∃ F : Fin (M₂+1) → ℝ, Function.Injective F ∧
      ∀ n, F n ∈ disps W P p x z l β r₀ a₀ (undo J z) j γ c₁ c₂ := by
  let shift (i : Fin (M₂+1)) : ℝ := ↑(i.val*M₁:ℕ)*s
  choose a ha' n hn' using fun i ↦ Chime.wrap hg₁' (x l/4) (shift i) u
  choose b hb' m hm' using fun i ↦ Chime.wrap hg₂' (a₀ j/4) (shift i) v
  refine ⟨fun i ↦ b i-a i,?_,?_⟩
  · intro i o he
    have h₀ := nearby hfree hg₁' hg₂' (ha' i) (ha' o) (hn' i) (hm' i) (hn' o) (hm' o) he
    apply Fin.ext
    rcases lt_trichotomy i.val o.val with h₁|h₁|h₁
    · exact (h₀.not_ge (spacing hd h₁)).elim
    · exact h₁
    rw [abs_sub_comm] at h₀
    exact (h₀.not_ge (spacing hd h₁)).elim
  intro i
  have hh : i.val*M₁ ≤ N := (Nat.mul_le_mul_right M₁ (Nat.le_of_lt_succ i.isLt)).trans hn
  exact ⟨a i,ha' i,b i,hb' i,rfl,_,project Z h hw Z₁ hl hf hg hg₁ hg₂ hs₁ hs₂
    ha hb hu hv hc hh (ha' i) (hb' i) (hn' i) (hm' i)⟩

end Ferry
end Riding
end Defect
end PMix.Fixed
