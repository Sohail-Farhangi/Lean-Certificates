module

public import PCoeff.AshGate

/-! # All high-product pins have an opening at any fixed scale -/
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

open Defect Peak PMix.Window
variable {π : Equiv.Perm (Fin k)} {T : Shining π} {g : ℝ}


open Peak.Channeled.Spot Peak.Channeled

variable {H : Block T.row T.L T.R 1} {f b' : Fin k → ℝ}

open Riding.Sea RankBand Traverse
variable {τ : ℝ}

variable {δ' R' : ℝ}

open Basin.Moor
variable {W : List (Fin k)}


namespace Bay
variable {D₁ : List (Fin k)}

open Harbor Flint
namespace Ash
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}

open Helm Cliff
variable {K L : ℝ}

open Boom

open Pier


open Swell

def Opens (T : Shining π) (δ Q L u : ℝ) (X z : Space k) :=
  ∀ {H : Block T.row T.L T.R 1} {x f : Space k}, X = widthMap H x →
    x ∈ slice T.R → z ∈ inlet T.row T.L → Wins H u x z f → Pin H x z f δ →
    ∀ {d}, d = |T.row.jump X ⬝ᵥ f| → δ ≤ d*(height T.row z ⬝ᵥ f) →
      Survey T H x z f d (Q*u)⁻¹ u ∧ Opening T H x z d (Q*u)⁻¹ L []

theorem opens (hg : Gauge T a K) (hδ : 0 < δ) (hQ : 2*wallRate T < Q) (hL : 12 ≤ L) :
    ∀ᶠ r in usual T, Opens T δ Q L r.1 r.2.1 r.2.2 := by
  have h₀ := (wallRate_large T)
  have h₁ : 0 < Q := by linarith only [hQ,h₀]
  obtain ⟨F,_,hF⟩ := Poplar.locate hg hδ (Q:=2*Q) (by linarith only [hQ,h₀])
    (fun _ _ ↦ 4^(12*k+3)*L)
  filter_upwards [entrants T,hF,Swell.first unit_small T]
  rintro ⟨u,X,z⟩ he ho hu H x f rfl hx hz hf hp d hs ht
  have h₂ := mul_pos h₁ hu.1
  have hd : 0 < d := lt_of_le_of_ne (by rw [hs]; exact abs_nonneg _) (by
    rintro rfl; rw [zero_mul] at ht; exact hδ.not_ge ht)
  have hb : 2*(Q*u)⁻¹*(wallRate T*u) < 1 := by
    rw [mul_comm 2, mul_assoc,inv_mul_lt_iff₀ h₂,mul_one,← mul_assoc]
    exact mul_lt_mul_of_pos_right hQ hu.1
  have h : Survey T H x z f d (Q*u)⁻¹ u := ⟨hg.size,hg.solitary,hx,hf,
    he hz (width_apply T.cut H hx).1,hs,hd,(inv_pos.mpr h₂).le,hu.1.le,hb⟩
  obtain ⟨_,hh⟩ := ho rfl hx hz hf hp hs ht
  exact ⟨h,from_gate h h₂ hL hh⟩

end Ash

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
