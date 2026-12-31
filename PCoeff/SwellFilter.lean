module

public import PCoeff.GulfLimit

/-! # The filter of properties outside a negligible normalized mass -/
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
namespace Swell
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


def Small (T : Shining π) (F : ℝ → Set (Joint k)) :=
  Tendsto (massRatio T.row T.L T.R F) (𝓝[>] 0) (𝓝 0)

theorem Small.mono (h : Small T F₁) (hl : ∀ u, F₂ u ⊆ F₁ u) : Small T F₂ := by
  have := law_one T.cut T.standard
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [unit_small] with u hu using div_nonneg measureReal_nonneg (scale_pos k hu).le
  filter_upwards [unit_small] with u hu using
    div_le_div_of_nonneg_right (measureReal_mono (hl u)) (scale_pos k hu).le

theorem Small.both (ha : Small T F₁) (hb : Small T F₂) :
    Small T (fun u ↦ F₁ u ∪ F₂ u) := by
  have := law_one T.cut T.standard
  unfold Small at ha hb
  have ht := ha.add hb
  rw [zero_add] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [unit_small] with u hu using div_nonneg measureReal_nonneg (scale_pos k hu).le
  filter_upwards [unit_small] with u hu
  unfold massRatio
  rw [← add_div]
  exact div_le_div_of_nonneg_right (measureReal_union_le _ _) (scale_pos k hu).le

def failSet (P : Set (ℝ × Joint k)) (u : ℝ) := {y : Joint k | (u,y) ∉ P}

def usual (T : Shining π) : Filter (ℝ × Joint k) where
  sets := {P | Small T (failSet P)}
  univ_sets := by
    change Small T (failSet Set.univ)
    apply (tendsto_const_nhds (x:=(0:ℝ))).congr
    intro u
    simp [massRatio,failSet]
  sets_of_superset := by
    intro A B ha h
    change Small T (failSet A) at ha
    change Small T (failSet B)
    exact ha.mono fun _ _ hb he ↦ hb (h he)
  inter_sets := by
    intro A B ha hb
    change Small T (failSet A) at ha
    change Small T (failSet B) at hb
    change Small T (failSet (A ∩ B))
    exact (ha.both hb).mono fun _ _ he ↦
      or_iff_not_imp_left.mpr fun h₁ h₂ ↦ he ⟨not_not.mp h₁,h₂⟩

end Swell

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
