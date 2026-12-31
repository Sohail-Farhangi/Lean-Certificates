module

public import PCoeff.BellLocal
public import PCoeff.EmberNear

/-! # A short residual comparison with separately bounded shift and defect -/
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
namespace Bell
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

open Riding.Spray
variable {d₁ : ℝ}

open Gate.Deck
variable {d₂ A₁ G₁ T₁ H₁ : ℝ}

open Spark
variable {u₁ u₂ : ℝ} {v₁ v₂ : Space k}

open Ember Glow
variable {κ : ℝ}

open Flare
variable {B' F' : ℝ}

open Riding.Ports
variable {ε : ℝ}


theorem near (hsym : Peak.Symmetric T) (hr : Solitary T.row)
    (he : Entrance T x z)
    (hy : x = widthMap H Y) (hY : Y ∈ slice T.R) (hf₀ : Short H f)
    (hc₀ : wallRate T*u₂ < minimum T)
    (hf : Above T.row x z f (1-u)) (hv : Above T.row x z v (1-u₁))
    (hs : d = |T.row.jump x ⬝ᵥ f|) (hg : g = |T.row.jump x ⬝ᵥ v|)
    (hg' : 0 < g) (hl : g/2 ≤ d) (hu : d ≤ K*g)
    (hm : d ≤ T.eps) (hm' : g ≤ T.eps)
    (ht : (K+1)*(height T.row z ⬝ᵥ v) < height T.row z ⬝ᵥ f)
    (hp : 0 < height T.row z ⬝ᵥ v) (ha : 0 ≤ u) (hb : 0 ≤ u₁)
    (hc : u+(K+1)*u₁ ≤ u₂) (hc' : u₂ < 1)
    (hh : ∀ n : ℕ, |d-n*g| ≤ g/2 → |d-n*g| ≤ b) :
    Near (T:=T) H Y z u₂ b := by
  obtain ⟨n,hn,hn',hn''⟩ := close hg' hl hu
  obtain ⟨w,hw,hw'⟩ := aligned (T.row.jump x) f v n
  rw [← hs,← hg] at hw'
  have hw₀ : 0 < height T.row z ⬝ᵥ w := by
    have hm₀ := (mul_le_mul_of_nonneg_right hn' hp.le).trans_lt ht
    have hh₀ := mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hp.le
    have hh₁ := hw.linear (height T.row z)
    rw [Nat.cast_one,one_mul] at hh₁
    rcases hh₁ with h|h <;> linarith only [hm₀,h,hh₀]
  have hl' : |T.row.jump x ⬝ᵥ w| ≤ g/2 := hw'.trans_le hn''
  have hn₀ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hk : u₁ ≤ (n:ℝ)*u₁ := le_mul_of_one_le_left hb hn₀
  have hcut := mul_le_mul_of_nonneg_right hn' hb
  obtain ⟨_,hR,_⟩ := T.toChanneled.room he.wide he.tall
  have h₁ := T.small.trans_le (T.toChanneled.bounds he.wide he.tall).2.2.1
  have ht' (j) : height T.row z ⬝ᵥ w < 2 * height T.row (undo (spell H) z) j := by
    have hh₀ := mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hp.le
    have hh₁ := hw.linear (height T.row z)
    rw [Nat.cast_one,one_mul] at hh₁
    have hh₂ := (mul_le_mul_of_nonneg_right hn' hp.le).trans_lt ht
    rcases hh₁ with h|h <;> linarith only [h,hf₀ _ he.tall j,hh₀,hh₂]
  subst x
  suffices h₀ : Above T.row (widthMap H Y) z w (1-u₂) from
    ⟨w,h₀,hw'.trans_le (hh n hn''),Ember.escape hsym hr hY he (by linarith only [hc,ha,hk,hb,hcut]) hc₀ h₀ ht'⟩
  apply hw.above hR h₁ he.sep hf hv (hs.symm.trans_le hm) (hg.symm.trans_le hm') hw₀
    (hl'.trans (hl.trans hm)) _ _ _ hc'
  · linarith only [hc,hc',hb,hk,hcut]
  · linarith only [hc,hc',ha,hk,hcut]
  rw [Nat.cast_one,one_mul]
  exact (add_le_add le_rfl hcut).trans hc


end Bell

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
