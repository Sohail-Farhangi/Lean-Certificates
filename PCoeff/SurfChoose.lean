module

public import PCoeff.SurfTerms

/-! # Choosing all constants before the width and the error parameter -/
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


theorem terms (hg : Gauge T a K) (hδ : 0 < δ) (hL : 0 < L) :
    ∃ b c A N Q C D R, Terms T a K δ L b c A N Q C D R := by
  let b := max 1 (max (Pier.breadth k K) (2/δ))
  have hb : 1 ≤ b := le_max_left _ _
  have hp : 0 < Bank.costFactor k := by unfold Bank.costFactor; positivity
  obtain ⟨c,hc,hc'⟩ := exists_between (div_pos (fee_pos T.cut) hp)
  obtain ⟨A,N,hs⟩ := choose_schedule k hb L hc
  let Q := max (N:ℝ) (((N:ℝ)+1)*L/(c/2))
  obtain ⟨D,hD,hD'⟩ : ∃ D : ℝ, 0 < D ∧ (N:ℝ)*(Q*(L+1)) ≤ Gulf.depth T * (D*T.eps) := by
    have he := T.small
    have hh := Gulf.depth_pos T
    obtain ⟨D,hD⟩ := exists_gt (max 0 ((N:ℝ)*(Q*(L+1))/(Gulf.depth T * T.eps)))
    exact ⟨D,(le_max_left _ _).trans_lt hD,
      ((div_le_iff₀ (mul_pos hh he)).mp ((le_max_right _ _).trans hD.le)).trans_eq (by ring)⟩
  have hr : ∀ᶠ R in atTop, Terms T a K δ L b c A N Q (Q*(1+premium A N)) D R := by
    filter_upwards [eventually_ready A N hc,eventually_ge_atTop (b/c),eventually_ge_atTop L,
      eventually_ge_atTop (Q*(L+1)),eventually_ge_atTop (Q/δ),
      eventually_ge_atTop ((N:ℝ)/a),eventually_ge_atTop (b*(Q*(L+1))/(c*a))]
      with R h h₁ h₂ h₃ h₄ h₅ h₆
    exact ⟨hg,hL,hδ,(le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _),
      (mul_comm _ _).trans_lt ((lt_div_iff₀ hp).mp hc'),hs,le_max_left _ _,
      (div_le_iff₀ (half_pos hc)).mp (le_max_right _ _),rfl,hD,hD',h,
      (div_le_iff₀ hc).mp h₁,h₂,h₃,(div_le_iff₀ hδ).mp h₄,
      (div_le_iff₀ hg.pos).mp h₅,(div_le_iff₀ (mul_pos hc hg.pos)).mp h₆⟩
  exact ⟨b,c,A,N,Q,_,D,hr.exists⟩

end Surf

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
