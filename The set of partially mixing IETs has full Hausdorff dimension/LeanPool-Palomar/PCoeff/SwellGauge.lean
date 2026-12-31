module

public import PCoeff.SwellAvoid
public import PCoeff.GulfAdmit

/-! # Selecting one threshold shared by all fixed error multipliers -/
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


structure Gauge (T : Shining π) (a K : ℝ) : Prop where
  size : 4 ≤ k
  symmetry : Peak.Symmetric T
  solitary : Solitary T.row
  pos : 0 < a
  wide : 5 ≤ K
  small : 2 ≤ a*K
  test : ∀ᶠ u in 𝓝[>] (0:ℝ), Below T a u

theorem gauge (hk : 4 ≤ k) (ht : Peak.Symmetric T) (hr : Solitary T.row) :
    ∃ a K : ℝ, Gauge T a K := by
  obtain ⟨a,ha,he⟩ := product_threshold T.toChanneled (by norm_num : (0:ℝ) < 1/2)
  refine ⟨a,max 5 (2/a),hk,ht,hr,ha,le_max_left _ _,(div_le_iff₀' ha).mp (le_max_right _ _),?_⟩
  exact (gently T.toChanneled).and he

theorem Gauge.check (h : Gauge T a K) (hc : 0 < C₁) :
    ∀ᶠ r in usual T, Below T a (C₁*r.1) ∧ C₁*r.1 ∈ Ioo (0:ℝ) 1 :=
  first ((dilate hc).eventually (h.test.and unit_small)) T

theorem entrants (T : Shining π) :
    ∀ᶠ r in usual T, r.2.2 ∈ inlet T.row T.L → r.2.1 ∈ slice T.R →
      Entrance T r.2.1 r.2.2 := by
  apply ae
  refine Eventually.of_forall fun _ ↦ ?_
  filter_upwards [law_separated T.cut T.standard,RankBand.law_independent T.cut]
    with y hs hi hz hx using ⟨hx,inlet_source hz,hs,hi⟩

end Swell

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
