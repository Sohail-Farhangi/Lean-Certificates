module

public import PCoeff.AxisStrip

/-! # Existence of the terminal primitive volume coefficient under solitude -/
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
open Mosaic Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

variable {R : ℝ}

variable {S : Finset (Fin k)}

open Radial
variable {α : Type*} {F₀ : Filter α} {b₀ u₀ : α → ℝ}


namespace Axis
open Real
variable {η K : ℝ} {m n : ℕ} {a₁ t₁ : ℝ → ℝ}

variable {l r : ℕ × ℕ} {f g : ℝ → ℝ} {U V : ℝ → Prop}

variable {Ω : Type*} [MeasurableSpace Ω] {H : Ω → ℝ} {H₁ H₂ : Ω → ℝ}
    {B₁ B₂ : Ω → Prop} {γ : ℝ → Ω}
variable {J J₁ J₂ G₁ : Ω → Set ℝ}
open Defect.Riding PMix.Zip
variable {Z₁ X₁ : Ω → Fin k → ℝ}

open Plume
variable {P : Plan k}

variable {F : ℝ → Set (Joint k)}

open Dock Defect.Riding.Barrier

open Defect.Riding.Ports

theorem key_limit (hk : 3 ≤ k) (hf : Solitary p) (ho : (interior (cone p)).Nonempty)
    (he : End p i B C) :
    Limit (strip p i (key p i C)) := by
  let _ := Fintype.ofFinite (Plan k)
  have hs : 1 ≤ slack k := by unfold slack; linarith only [Nat.cast_nonneg (α:=ℝ) k]
  refine cover he.valid ho (i:=i) (a:=1+2*(4*slack k+1)) (by linarith only [hs]) hs Finset.univ
    (fun P ↦ on_strip _ _ (key_tests he P _)) ?_
  rintro u hu ⟨x,z⟩ ⟨⟨hx,hz⟩,⟨⟨⟨h₀,h₁,h₂,h₃,h₄⟩,ha⟩,hi⟩⟩
  have hd : 0 < spanLen C x := h₁
  have hw : 2*spanLen C x < x i := h₂
  have hn : C ≠ [] := by intro h; simp [h,spanLen] at hd
  have T : Deal p x z i B C (u*(height p z ⬝ᵥ x)) :=
    ⟨he,hx,interior_subset hz,by linarith only [hd,hw],h₄⟩
  rcases T.locate hk ho h₀ hn hf hu rfl hi ha.2 h₃ hw with h|⟨Q,_,_,h⟩
  · exact Or.inl ⟨⟨hx,hz⟩,⟨h,ha⟩,hi⟩
  exact Or.inr ⟨Q,Finset.mem_univ _,h⟩

end Axis

end Strand

end Hinge

end Prism
end PMix.Fixed
