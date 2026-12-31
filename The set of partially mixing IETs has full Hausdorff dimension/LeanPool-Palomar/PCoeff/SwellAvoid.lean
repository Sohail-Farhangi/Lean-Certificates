module

public import PCoeff.SwellFilter

/-! # Using scaled exclusions and full-measure facts simultaneously -/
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


theorem avoid (h : Small T F₁) : ∀ᶠ a in usual T, a.2 ∉ F₁ a.1 := by
  change Small T (failSet {a | a.2 ∉ F₁ a.1})
  exact h.mono fun _ _ h ↦ not_not.mp h

theorem small_iff : Small T F₁ ↔ ∀ᶠ a in usual T, a.2 ∉ F₁ a.1 := by
  refine ⟨avoid,fun h ↦ ?_⟩
  change Small T (failSet {a | a.2 ∉ F₁ a.1}) at h
  exact h.mono fun _ _ h hn ↦ hn h

theorem exclude (h : Small T F₁) (hc : 0 < C₁) :
    ∀ᶠ a in usual T, a.2 ∉ F₁ (C₁*a.1) :=
  avoid (F₁:=fun u ↦ F₁ (C₁*u)) (Helm.enlarged (F:=F₁) h hc)

theorem ae {p : ℝ × Joint k → Prop}
    (h : ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ᵐ a ∂pairedLaw T.row T.L T.R, p (u,a)) :
    ∀ᶠ a in usual T, p a := by
  change Small T (failSet {a | p a})
  apply (tendsto_const_nhds (x:=(0:ℝ))).congr'
  filter_upwards [h] with u hu
  have hh : pairedLaw T.row T.L T.R (failSet {a | p a} u) = 0 := hu
  simp [massRatio,Measure.real,hh]

theorem first {p : ℝ → Prop} (h : ∀ᶠ u in 𝓝[>] (0:ℝ), p u) (T : Shining π) :
    ∀ᶠ a in usual T, p a.1 :=
  ae (p:=fun a ↦ p a.1) (h.mono fun _ hu ↦ Eventually.of_forall fun _ ↦ hu)

end Swell

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
