module

public import PCoeff.CordBottom
public import PCoeff.MirrorStart

/-! # Exposing the opposite terminal suffix -/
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

namespace Cord
variable {g h m n : Fin k} {D E W A₁ A₂ : List (Fin k)}
variable {d₀ d₁ : Fin k → Fin k → Prop}

open Defect.Riding Defect.Riding.Ports


open Shape

theorem swap (hs : Solitary p) (L : End p w B (A++j::D)) (ht : p.top = E++j::U) :
    ∃ q, Solitary q ∧ End q j E U ∧ q.bottom = p.top ∧
      q.top = pivotRow w B D (A++[j]) ∧ Retain p.bottom q.top w j := by
  obtain ⟨X,hX⟩ := L.top
  have hb : p.bottom = pivotRow w B (A++[j]) D := by simp [L.bottom,pivotRow]
  let q : Rows (Fin k) := ⟨X++[w],pivotRow w B D (A++[j])⟩
  have hr : Reach p q := turnT L.valid hX hb
  have hn := hr.valid L.valid
  refine ⟨turn q,Mirror.solitary (hs.forward hr),⟨valid_turn hn,⟨B++[w]++D++A,?_⟩,hX.symm.trans ht⟩,
    hX.symm,rfl,?_⟩
  · simp [Shape.turn,q,pivotRow]
  intro a b h₁ h₂ he
  exact spare L.valid.2.1 (fun a ↦ (L.valid.2.2 a).2) hb rfl hn.2.1 ⟨A,rfl⟩ h₁ h₂ he

end Cord

end Strand

end Hinge

end Prism
end PMix.Fixed
