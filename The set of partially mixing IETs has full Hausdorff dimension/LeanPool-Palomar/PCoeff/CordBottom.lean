module

public import PCoeff.CordWrap
public import PCoeff.CordEnclosed

/-! # The lower signed passage in any solitary order -/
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


theorem bottom (hs : Solitary p) (L : End p w B C)
    (h : Sail p z w a U j) (hu : vector U = right p j - right p w) :
    Plain p.bottom z (0 ≤ ·) w a U j := by
  cases h with
  | stay => exact .stop _ _
  | @step _ n _ _ U hn h =>
    obtain ⟨D,E,rfl,hv⟩ := recover L.valid.2.1 (fun a ↦ (L.valid.2.2 a).2) L.bottom hu
    have hc : ∀ a ∈ U, a ∈ D++j::E :=
      fun _ he ↦ List.mem_append.mpr (Or.inl (hv.mem_iff.mp he))
    have gt : Guide p p z (0 ≤ ·) U := by
      intro i hi m t ht
      rcases ht with hh|⟨_,he|⟨ht,_⟩⟩
      · exact .inl hh
      · exact .inr he
      exact (distinct L (hc _ hi) (last_unique ht L.top)).elim
    rcases hn with ⟨ht,he⟩|⟨_,he|⟨_,o,ho,he⟩⟩
    · exact .step ht he (enclosed hs L h gt hc (remainder he hu))
    · exact (no_next L.valid.1 (fun a ↦ (L.valid.2.2 a).1) L.top he).elim
    exact (noWrap hs L ho he hv (gt.follows h)).elim

end Cord

end Strand

end Hinge

end Prism
end PMix.Fixed
