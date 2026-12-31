module

public import PCoeff.CordGuide
public import PCoeff.CordRecover

/-! # A signed path enclosed by the suffix must be direct -/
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


theorem enclosed {P : ℝ → Prop} (hs : Solitary q) (L : End q w B C)
    (h : Sail p z i a U j) (gt : Guide p q z P U)
    (hc : ∀ a ∈ U, a ∈ C) (hu : vector U = right q j - right q i) :
    Plain q.bottom z P i a U j := by
  induction h with
  | stay => exact .stop _ _
  | @step i m j a U hn h ih =>
    rcases gt i List.mem_cons_self m a hn with ⟨ht,he⟩|ht
    · exact .step ht he (ih gt.tail (fun _ h ↦ hc _ (List.mem_cons_of_mem _ h)) (remainder he hu))
    obtain ⟨A,V,rfl,_⟩ := List.eq_append_cons_of_mem (hc i List.mem_cons_self)
    have hh : q.bottom = (B++[w]++A)++i::V := by simp [L.bottom]
    obtain ⟨D,E,rfl,hv⟩ := recover L.valid.2.1 (fun a ↦ (L.valid.2.2 a).2) hh hu
    exact (detour hs L hv ht (gt.tail.follows h)).elim

end Cord

end Strand

end Hinge

end Prism
end PMix.Fixed
