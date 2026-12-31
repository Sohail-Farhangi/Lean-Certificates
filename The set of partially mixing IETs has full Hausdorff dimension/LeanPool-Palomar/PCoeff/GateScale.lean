module

public import PCoeff.GateRegular

/-! # Positive dilation preserves regular width signals -/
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


theorem pin_scale (hs : 0 < s) :
    Pinched (s • x) w S δ b ↔ Pinched x w S δ b := by
  have he (y : Fin k → ℝ) : Pinched y w S δ b ↔ S.Nonempty ∧ w ∉ S ∧
      (∀ i ∈ S, y i ≤ b*y w) ∧ (∀ i ∉ S, k * (b*y w) ≤ δ * y i) :=
    ⟨fun h ↦ ⟨h.hit,h.out,h.small,h.apart⟩,fun h ↦ ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩⟩
  simp only [he,Pi.smul_apply,smul_eq_mul,mul_left_comm b s,mul_left_comm (k:ℝ) s,
    mul_left_comm δ s,mul_le_mul_iff_right₀ hs]

theorem clean_scale (hs : 0 < s) :
    CleanWidths p w b δ (s • x) ↔ CleanWidths p w b δ x := by
  simp only [CleanWidths,Uncrowded,pin_scale hs,Pi.smul_apply,map_smul,smul_eq_mul,
    mul_left_comm b s,mul_left_comm (k:ℝ) s,abs_mul,abs_of_pos hs,mul_lt_mul_iff_right₀ hs]

theorem calm_scale (hs : 0 < s) :
    Calm p D δ (s • x) ↔ Calm p D δ x := by
  simp only [Calm,Hazard.Span.alarm_iff hs]

end Gate


end Strand

end Hinge

end Prism
end PMix.Fixed
