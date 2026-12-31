module

public import PCoeff.DeckParse
public import PCoeff.CylPack
public import PCoeff.SiteAppend

/-! # A ball meets little critical mass inside one fixed parsing pattern -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Deck
open PMix.Tree PMix.Fixed.Pressure PMix.Fixed.Radial.Plant Real
open scoped Classical
variable {α ι η : Type} [Fintype ι] [Fintype η] {n m : ℕ} {G : Gauge α} {C R ρ : ℝ}

namespace Pack
variable (D : Pack G C ρ n ι η)

open Radial
variable {d q : ℕ} {x : Space d} {r : ℝ} (V : Plane G d)

def Touch (w : List (ι ⊕ η)) (x : Space d) (r : ℝ) :=
  exp (-V.a*D.depth w) ≤ r ∧ ∃ z ∈ V.tile (D.join w), ‖z-x‖ ≤ r

theorem near {w : List (ι ⊕ η)} (he : D.Touch V w x r) :
    ∀ z ∈ V.tile (D.join w), ‖z-x‖ ≤ (V.D+1)*r := by
  obtain ⟨hd,y,hy,hx⟩ := he
  intro z hz
  rw [add_mul,one_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub z y x).trans (add_le_add
    ((V.diameter _ z hz y hy).trans (mul_le_mul_of_nonneg_left hd V.bound)) hx)

theorem align {w : List (ι ⊕ η)} (h : D.depth w = q) :
    ∃ v : Word α q, List.ofFn v = D.unwrap w := by
  subst q
  exact ⟨_,D.join_list w⟩

theorem rewrite_tile {w : List (ι ⊕ η)} {v : Word α q}
    (h : List.ofFn v = D.unwrap w) : V.tile v = V.tile (D.join w) :=
  Site.congr_word (fun w ↦ V.tile w) (h.trans (D.join_list _).symm)

end Pack

end Deck

end PMix.Fixed
