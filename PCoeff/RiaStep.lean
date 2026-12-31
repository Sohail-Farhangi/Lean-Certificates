module

public import PCoeff.RiaCarry

/-! # Restricted interval lengths satisfy a Rauzy step -/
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


namespace Ria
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


theorem split (hG : MeasurableSet G) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    share G (Ico s (s+(a+b))) = share G (Ico s (s+a)) + share G (Ico (s+a) (s+a+b)) := by
  have hd : Disjoint (G ∩ Ico s (s+a)) (G ∩ Ico (s+a) (s+a+b)) :=
    disjoint_left.mpr fun _ hx hy ↦ hx.2.2.not_ge hy.2.1
  unfold share
  rw [← measureReal_union hd (hG.inter measurableSet_Ico)
    (measure_ne_top_of_subset inter_subset_right measure_Ico_lt_top.ne)
    (measure_ne_top_of_subset inter_subset_right measure_Ico_lt_top.ne),← inter_union_distrib_left,
    Ico_union_Ico_eq_Ico (le_add_of_nonneg_right ha) (le_add_of_nonneg_right hb),add_assoc]

theorem views (hc : Carried p x G G) (σ : Side) (i : Fin k) :
    sizes p x G i = share G (piece (p.winning σ) x i) ∧
    sizes p x G i = share G (piece (p.losing σ) x i) := by
  cases σ
  · exact ⟨rfl,hc.full i⟩
  exact ⟨hc.full i,rfl⟩

theorem change (h : Step p e₀ r₀) (hp : p.Valid) (hw : WidthStep e₀ x a₀)
    (hG : MeasurableSet G) (hc : Carried p x G G) :
    sizes p x G = e₀.matrix ℝ *ᵥ sizes r₀ a₀ G := by
  have hy := (h.width_iff.mp hw).1
  have hc' := carry (show Walk p [e₀] r₀ from .cons h (.nil _)) hp ⟨a₀,hw,hy,rfl⟩ hc
  have hs := h.cuts hp hw
  have hh (i : Fin k) (hi : i ≠ e₀.winner) : sizes p x G i = sizes r₀ a₀ G i := by
    rw [(views hc e₀.side i).1,(views hc' e₀.side i).1]
    unfold piece
    rw [hs.win,hw.2.2.2 _ hi]
  ext i
  rcases eq_or_ne i e₀.winner with rfl|hn
  · rw [e₀.mul_winner,← hh _ h.1.symm,(views hc e₀.side _).1,
      (views hc' e₀.side _).1,(views hc e₀.side e₀.loser).2]
    unfold piece
    rw [hs.win,hs.lose_tail,← hs.win_tail]
    have h₀ : x e₀.winner = a₀ e₀.winner + x e₀.loser := by linarith only [hw.2.2.1]
    rw [h₀]
    exact split hG (hy _).le (hw.1 _).le
  rw [e₀.mul_other _ hn]
  exact hh _ hn

end Ria
end Riding
end Defect
end PMix.Fixed
