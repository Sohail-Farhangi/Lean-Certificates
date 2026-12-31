module

public import PCoeff.SurfTerms
public import PCoeff.SwellSingle

/-! # Transferring the error budget to an improved comparison -/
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
namespace Surf
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}

open Helm Cliff
variable {K L : ℝ}

open Boom

open Pier
variable {D F₀' : ℝ}

open Riding.Wake
variable {A₀ J₀ : ℕ} {b₁ c₁ h₁ : ℝ}

open Cape Riding.Rill PMix.SectionMap Radial.Upper

open Gulf
variable {F₁ F₂ : ℝ → Set (Joint k)} {P₁ P₂ : Set (ℝ × Joint k)} {C₁ : ℝ}

open Swell
variable {F₁' : ℝ} {m₁ n₁ : ℕ}

variable (h : Terms T a K δ L b c A₀ N₀ Q C₁ F₁' R)
include h


theorem Terms.price (hu : 0 ≤ u) (hm : (m₁:ℝ) ≤ Q) (hn : (n₁:ℝ) ≤ Q) :
    (m₁:ℝ)*u + n₁*(premium A₀ N₀*u) ≤ C₁*u := by
  have hp := zero_le_one.trans (premium_ge A₀ N₀)
  rw [h.fee]
  exact (add_le_add (mul_le_mul_of_nonneg_right hm hu)
    (mul_le_mul_of_nonneg_right hn (mul_nonneg hp hu))).trans_eq (by ring)

theorem Terms.reduced (hl : g ≤ N₀*d) (hs : (N₀:ℝ)*s < g) (hp : 0 ≤ s) :
    s < g ∧ s < d := by
  have hn : 1 ≤ (N₀:ℝ) := by exact_mod_cast h.many
  exact ⟨(le_mul_of_one_le_left hp hn).trans_lt hs,
    lt_of_mul_lt_mul_left (hs.trans_le hl) (by positivity)⟩

theorem Terms.moved (he : Entrance T x z)
    (hf : Above T.row x z f (1-u)) (hv : Above T.row x z v (1-premium A₀ N₀*u))
    (hs : |T.row.jump x ⬝ᵥ f| ≤ T.eps) (hg : |T.row.jump x ⬝ᵥ v| ≤ T.eps)
    (hb : Riding.Rill.Blend m₁ n₁ f v X)
    (ht : 0 < height T.row z ⬝ᵥ X) (hd : |T.row.jump x ⬝ᵥ X| ≤ T.eps)
    (hu : 0 ≤ u) (hc : C₁*u < 1) (hm : (m₁:ℝ) ≤ Q) (hn : (n₁:ℝ) ≤ Q) :
    Above T.row x z X (1-C₁*u) := by
  obtain ⟨_,hR,_⟩ := T.toChanneled.room he.wide he.tall
  have ha := T.small.trans_le (T.toChanneled.bounds he.wide he.tall).2.2.1
  exact hb.above hR ha he.sep hf hv hs hg ht hd ((le_mul_of_one_le_left hu h.base).trans_lt hc)
    ((mul_le_mul_of_nonneg_right h.rate hu).trans_lt hc) (h.price hu hm hn) hc

end Surf

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
