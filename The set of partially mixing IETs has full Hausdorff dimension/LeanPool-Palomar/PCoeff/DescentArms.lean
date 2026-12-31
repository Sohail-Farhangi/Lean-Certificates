module

public import PCoeff.DescentSign

/-! # Both endpoints after an internal reverse move remain active -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

namespace Strand
open Mosaic PMix.Fixed.Prism.Hinge.Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

namespace Descent
variable {S : Finset (Fin k)} {R : Rows (Fin k) → (Fin k → ℝ) → Prop}

variable {D E : ℕ → ℝ} {W Z : ℕ → Fin k → ℝ}


theorem armed_pre (he : Step p e q) (hw : e.winner ∈ S) (hl : e.loser ∈ S)
    (z : Fin k → ℝ) : Armed S p z := by
  obtain ⟨σ,a,b⟩ := e
  obtain ⟨_,A,B,C,_,_,rfl,_⟩ := he
  cases σ
  · exact ⟨fun _ ↦ ⟨b,hl,B++a::C,by simp [orient]⟩,fun _ ↦ ⟨a,hw,A,rfl⟩⟩
  exact ⟨fun _ ↦ ⟨a,hw,A,rfl⟩,fun _ ↦ ⟨b,hl,B++a::C,by simp [orient]⟩⟩

theorem up_pre (he : Step p e q) (hp : p.Valid)
    (hs : e.side = side z) (hi : 0 < Suspend.up q z i) :
    0 < Suspend.up p (e.matrix ℝ *ᵥ z) i := by
  have h := signed he hp z
  unfold Suspend.up at hi ⊢
  cases ha : e.side
  · have hu := h.win i
    rw [ha,Rows.winning,Rows.winning] at hu
    rwa [← hu]
  by_cases hh : i = e.loser
  · subst i
    have hu := h.lose_tail
    rw [ha,Rows.losing] at hu
    rw [hu]
    by_contra hn
    simp [side,hn,ha] at hs
  have hu := h.lose i hh
  rw [ha,Rows.losing,Rows.losing] at hu
  rwa [← hu]

end Descent

end Strand

end Hinge

end Prism
end PMix.Fixed
