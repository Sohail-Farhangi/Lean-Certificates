module

public import PCoeff.BowerSequence
public import PCoeff.TroveLittle

/-! # At a guarded cut, narrow mass beyond the error produces an earlier sweep -/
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
namespace Bower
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

open Cairn Traverse.Bank.Trove
variable {b₂ b₃ : ℝ}

variable {B₀ Q₀ U₀ A₂ E₂ : ℝ}


theorem before (he : Entrance T x z) (h : Walk T.row M q) (hw : Widths M x y)
    (hg : Guard D t T.row M x z)
    (hb : Bounds T d u a D t b N₀) (hb' : 0 ≤ b) :
    little D y (height q (undo M z)) < Bank.costFactor k*D*t + k*b ∨
    ∃ i, Sweep T x z d a u N₀ M D t b i := by
  have hd := hb.pos.trans_le hb.width
  have ht := zero_lt_one.trans_le hb.time
  have hz := source_base T.cut T.standard he.tall
  have hi := Bank.init_le (x:=x) hd ht he.pos
    (fun i ↦ ((height_le hz.1 i).trans_eq hz.2).trans hb.time)
  have hf := Bank.Trove.split hd ht (hg (v:=M) (List.prefix_refl _) h hw)
  have ha := conserved h T.standard.1 hw z
  rw [dotProduct_comm,dotProduct_comm (height T.row z)] at ha
  rcases lt_or_ge (little D y (height q (undo M z))) (Bank.costFactor k*D*t+k*b) with hl|hl
  · exact Or.inl hl
  rw [Bank.price_identity] at hl
  have h₀ : Bank.cap k D t + (∑ _ : Fin k, b) <
      Bank.purse D t x (height T.row z) - Bank.purse D t y (height q (undo M z)) := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    linarith only [hi,hf,ha,hl,mul_pos hd ht]
  obtain ⟨i,hh⟩ := Bank.Trove.choose h T.standard.1 hw hg hd ht (F₀:=fun _ ↦ b)
    (fun _ ↦ hb') h₀
  exact Or.inr ⟨i,hb.materialize he le_rfl hh⟩

end Bower

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
