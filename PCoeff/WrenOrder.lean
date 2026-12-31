module

public import PCoeff.WrenAdvance
public import PCoeff.WrenRotate

/-! # The heights paid in a run are ordered along its original suffix -/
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
namespace Wren
open Gate.Deck
variable {D F K L H₀ A₀ G₀ : ℝ} {h₀ h₁ : Space k} {ρ : Side} {e' : Arrow (Fin k)}

def fixed (σ : Side) (l : List (Arrow (Fin k))) := ∀ e ∈ l, e.side = σ

theorem order_pay (h : Walk p l q) (hp : p.Valid) (hv : product ℝ l *ᵥ z ∈ cone p)
    (hs : fixed σ l) (ht : p = orient σ (A++[i]) (B++i::W)) (hb : i ∉ B) :
    ordered W (height p (product ℝ l *ᵥ z)) (height q z)
      (height p (product ℝ l *ᵥ z) i) := by
  induction h generalizing W with
  | nil =>
    simp [product] at hv ⊢
    exact List.pairwise_of_forall (by intro m n; simp [height_nn hv i])
  | @cons p r q e l he h ih =>
    obtain ⟨hi,U,rfl,hr⟩ := Wren.rotate he (hs e List.mem_cons_self) ht hb
    have hp' := he.valid hp
    rw [show product ℝ (e::l) = e.matrix ℝ * product ℝ l by rfl,← mulVec_mulVec] at hv ⊢
    have ho := ih hp' (cone_step (signed he hp _) hv) (fun m hm ↦ hs m (List.mem_cons_of_mem _ hm)) hr
    have hy := (hp'.losing σ).1
    rw [hr,losing_orient] at hy
    have hj := (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_append.mp hy).2.1).2).1
    have hi' : i ≠ e.loser := hi ▸ he.1
    have h₁ := height_step (signed he hp (product ℝ l *ᵥ z))
    have h₂ (m) (hm : m ≠ e.loser) :
        height r (product ℝ l *ᵥ z) m = height p (e.matrix ℝ *ᵥ (product ℝ l *ᵥ z)) m := by
      rw [h₁,Pairs.apply_row,Pairs.move,ite_eq_right hm]
    rw [h₂ i hi'] at ho
    refine advance hj ?_ h₂ ho
    rw [h₁,Pairs.apply_row,Pairs.move,ite_eq_left rfl,hi]

end Wren

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
