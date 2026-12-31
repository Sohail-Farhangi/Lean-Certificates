module

public import PCoeff.GateCover
public import PCoeff.GateCharge

/-! # The exceptional volume is of lower order -/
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

variable {R : ℝ}

variable {S : Finset (Fin k)}

open Radial
variable {α : Type*} {F₀ : Filter α} {b₀ u₀ : α → ℝ}

open Dock Return PMix.Marker
variable {δ : ℝ} {Y₀ : ℝ → Set (Joint k)}

open Shape
variable {β : Bool} {Q : ℝ}

namespace Gate
open Sector Traverse.Twins
variable {E J : List (Arrow (Fin k))}

open Dusk
variable {D b₁ : ℝ}

open Plume
variable {P : Plan k} {η K : ℝ} {F : ℝ → Set (Joint k)}


open Defect.Riding.Ports

theorem fading (p : Rows (Fin k)) (hk : 3 ≤ k) (hf : Solitary q)
    (ho : (interior (cone q)).Nonempty) (he : End q i B C)
    (hδ : 0 < δ) (hQ : 0 < Q) : Fades (excluded p q i C δ Q) := by
  let _ := Fintype.ofFinite (Plan k)
  have hs : 1 ≤ slack k := by unfold slack; linarith only [Nat.cast_nonneg (α:=ℝ) k]
  refine fading_cover p he ho (a:=1+2*(4*slack k+1)) (by linarith only [hs]) hs hδ hQ Finset.univ
    (fun _ ↦ Subset.rfl) ?_
  rintro u hu ⟨x,z⟩ ⟨⟨⟨hx,hz⟩,⟨⟨⟨h₀,h₁,h₂,h₃,h₄⟩,ha⟩,hi⟩⟩,_⟩
  have hd : 0 < spanLen C x := h₁
  have hw : 2*spanLen C x < x i := h₂
  have hn : C ≠ [] := by intro h; simp [h,spanLen] at hd
  have T : Deal q x z i B C (u*(height q z ⬝ᵥ x)) :=
    ⟨he,hx,interior_subset hz,by linarith only [hd,hw],h₄⟩
  rcases T.locate hk ho h₀ hn hf hu rfl hi ha.2 h₃ hw with h|⟨Q,hq,_,h⟩
  · exact Or.inl ⟨⟨hx,hz⟩,⟨h,ha⟩,hi⟩
  exact Or.inr ⟨Q,Finset.mem_univ _,hq,h⟩


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
